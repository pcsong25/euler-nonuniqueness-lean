import EulerLean.Vortex.SourceSaddleRateDifference
import EulerLean.Vortex.PhasePrimitive
import EulerLean.Patch.SourceShapePathRegularity

/-! The literal scalar section delay, distinct from the angular P(U). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionDelayPrimitive
open Set Filter MeasureTheory Intrinsic FullChartSmooth
open scoped Topology Interval ContDiff

def a (u:ℝ):ℝ := coordinateRate (1,u,0)
def D (u:ℝ):ℝ := SourceSaddleRateDifference.coefficientU (1,u,0) (1,0,0)/a u
def Q (u:ℝ):ℝ := ∫v in (0:ℝ)..u,D v
def sourceD (u:ℝ):ℝ := (a u-lambda)/(a u*u)

private theorem a_zero : a 0=lambda := by
  simpa only [a,lambda,div_one] using coordinateRate_reference 1 (by norm_num)

theorem D_cancellation {u:ℝ}(hu:|u|≤1/16):D u*(a u*u)=a u-lambda := by
  have hp:(1,u,0)∈smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have h0:((1,0,0):ℝ×ℝ×ℝ)∈smallSaddleBox := by norm_num [smallSaddleBox]
  have ha:0<a u := (coordinateRate_smallChart_smooth_pos 1 u 0 (by norm_num) hu (by norm_num)).2
  have he:=SourceSaddleRateDifference.column_difference hp h0
  simp only [sub_self,mul_zero,zero_add,add_zero,sub_zero] at he
  change a u-a 0=SourceSaddleRateDifference.coefficientU (1,u,0) (1,0,0)*u at he
  rw [a_zero] at he
  dsimp only [D]
  field_simp
  nlinarith only [he]

theorem D_eq_sourceD {u:ℝ}(hu:|u|≤1/16)(h0:u≠0):D u=sourceD u := by
  have ha:0<a u := (coordinateRate_smallChart_smooth_pos 1 u 0 (by norm_num) hu (by norm_num)).2
  exact (eq_div_iff (mul_ne_zero ha.ne' h0)).mpr (D_cancellation hu)

private theorem a_eq_branch {u:ℝ}(hu:|u|≤1/16):
    a u=PhasePrimitive.branchRate (PhasePrimitive.radius u) := by
  let p:Parameters:=((1,u,0),(0,0))
  let z:Plane:=(inverseTuple p).1.1
  let w:Plane:=(inverseTuple p).1.2
  have hp:p.1∈smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hq:inverseTuple p∈LocalChart.physicalDomain 0 :=
    LocalChart.inverseTuple_mem_physicalDomain 0 p
      (LocalChart.source_box_mem_parameterDomain 0 p hp (by simp only [p,sub_self,abs_zero];positivity))
  obtain ⟨hz,hw⟩:=LocalChart.physical_nonzero 0 _ hq
  obtain ⟨hA,hU,hV⟩:=EulerLean.Patch.SourceShapePathRegularity.coordinates_eq p hp (q:=inverseTuple p) rfl
  change Intrinsic.A z w=1 at hA
  change ActualSaddle.U z w=u at hU
  change ActualSaddle.V z w=0 at hV
  have hRate:=actual_rate_eq_coordinateRate 0 _ hq
  rw [hA,hU,hV] at hRate
  change ActualSaddle.rate z w=a u at hRate
  rw [←hRate,PhasePrimitive.actual_rate_eq_branchRate hz hw hA hV hq.2.1]
  congr 1
  have hR:=PhasePrimitive.radius_actualU hz hw hA hV
  change PhasePrimitive.radius (ActualSaddle.U z w)=R z w at hR
  rw [hU] at hR
  exact hR.symm

private theorem radius_jet_zero : HasDerivAt PhasePrimitive.radius (1/2) 0 := by
  have hx:= (hasDerivAt_id (0:ℝ)).div_const 2
  have hs:=((hx.pow 2).add_const 4).sqrt (by norm_num)
  have hr:=((hx.add hs).div_const 2).pow 2
  have h4:Real.sqrt 4=2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  convert! hr using 1
  · funext x
    simp only [PhasePrimitive.radius,inverseRadius,inverseRadiusRatio,one_mul]
    rfl
  · norm_num [h4]

private theorem branch_jet_one : HasDerivAt PhasePrimitive.branchRate (-2*Real.sqrt 2) 1 := by
  have hx:=hasDerivAt_id (1:ℝ)
  have hs:=((hx.pow 2).const_add 1).sqrt (by norm_num)
  have hc:=((hx.const_mul 2).sub_const 1).sqrt (by norm_num)
  have hr:=(((hx.add_const 1).mul hs).mul hc).div (hx.pow 3) (by norm_num)
  have hroot:Real.sqrt 2≠0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  convert! hr using 1
  norm_num [PhasePrimitive.branchRate]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

private theorem a_jet_zero : HasDerivAt a (-Real.sqrt 2) 0 := by
  have hb:HasDerivAt PhasePrimitive.branchRate (-2*Real.sqrt 2) (PhasePrimitive.radius 0) := by
    rw [PhasePrimitive.radius_zero]
    exact branch_jet_one
  have h:=hb.comp 0 radius_jet_zero
  have he:a=ᶠ[𝓝 (0:ℝ)] fun u=>PhasePrimitive.branchRate (PhasePrimitive.radius u) := by
    filter_upwards [Icc_mem_nhds (show -(1:ℝ)/16<0 by norm_num) (show (0:ℝ)<1/16 by norm_num)] with u hu
    exact a_eq_branch (abs_le.mpr ⟨by linarith [hu.1],hu.2⟩)
  exact (h.congr_of_eventuallyEq he).congr_deriv (by ring)

theorem D_zero : D 0=-(1:ℝ)/2 := by
  have hDiff:HasDerivAt a
      (fderiv ℝ coordinateRate (1,0,0) (0,1,0)) 0 := by
    have hf:HasFDerivAt coordinateRate (fderiv ℝ coordinateRate (1,0,0)) (1,0,0) :=
      ((coordinateRate_smallChart_smooth_pos 1 0 0 (by norm_num) (by norm_num)
        (by norm_num)).1.differentiableAt (by simp)).hasFDerivAt
    have hg:=((hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))))
    convert! hf.comp_hasDerivAt 0 hg using 1
  have hCoeff:SourceSaddleRateDifference.coefficientU (1,0,0) (1,0,0)=
      fderiv ℝ coordinateRate (1,0,0) (0,1,0) := by
    simp only [SourceSaddleRateDifference.coefficientU,SourceSaddleRateDifference.average,
      SourceSaddleRateDifference.segment,sub_self,smul_zero,add_zero,
      intervalIntegral.integral_const,sub_zero,one_smul]
  have he:=hDiff.unique a_jet_zero
  rw [D,a_zero,hCoeff,he]
  unfold lambda
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']

theorem continuousOn_D : ContinuousOn D (Icc (-(1:ℝ)/16) (1/16)) := by
  have hp (u:ℝ)(hu:u∈Icc (-(1:ℝ)/16) (1/16)):(1,u,0)∈smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;> linarith only [hu.1,hu.2]
  have h0:((1,0,0):ℝ×ℝ×ℝ)∈smallSaddleBox := by norm_num [smallSaddleBox]
  have hc:ContinuousOn (fun u:ℝ=>SourceSaddleRateDifference.coefficientU (1,u,0) (1,0,0))
      (Icc (-(1:ℝ)/16) (1/16)) := by
    have hc0:ContinuousOn
        (fun p:SourceSaddleRateDifference.Shape×SourceSaddleRateDifference.Shape=>
          (Function.uncurry SourceSaddleRateDifference.average p) ((0,1,0):SourceSaddleRateDifference.Shape))
        (smallSaddleBox×ˢsmallSaddleBox) :=
      SourceSaddleRateDifference.continuousOn_average.clm_apply continuousOn_const
    have hm:ContinuousOn
        (fun u:ℝ=>(((1,u,0):SourceSaddleRateDifference.Shape),((1,0,0):SourceSaddleRateDifference.Shape)))
        (Icc (-(1:ℝ)/16) (1/16)) := by fun_prop
    have hh:=hc0.comp hm (fun u hu=>⟨hp u hu,h0⟩)
    simpa only [Function.uncurry,SourceSaddleRateDifference.coefficientU] using! hh
  have ha:ContinuousOn a (Icc (-(1:ℝ)/16) (1/16)) := by
    intro u hu
    have hh:ContinuousAt coordinateRate (1,u,0) :=
      (coordinateRate_smallChart_smooth_pos 1 u 0 (by norm_num)
        (abs_le.mpr ⟨by linarith [hu.1],hu.2⟩) (by norm_num)).1.continuousAt
    have hh2:=ContinuousAt.comp (f:=fun v:ℝ=>((1:ℝ),v,(0:ℝ))) (g:=coordinateRate) (x:=u)
      hh (by fun_prop : ContinuousAt (fun v:ℝ=>((1:ℝ),v,(0:ℝ))) u)
    simpa only [a] using! hh2.continuousWithinAt
  have hh:=hc.div ha (fun u hu=>(coordinateRate_smallChart_smooth_pos 1 u 0 (by norm_num)
    (abs_le.mpr ⟨by linarith [hu.1],hu.2⟩) (by norm_num)).2.ne')
  simpa only [D] using! hh

theorem Q_zero : Q 0=0 := intervalIntegral.integral_same

theorem intervalIntegrable_D {u v:ℝ}
    (hu:u∈Icc (-(1:ℝ)/16) (1/16)) (hv:v∈Icc (-(1:ℝ)/16) (1/16)):
    IntervalIntegrable D volume u v :=
  (continuousOn_D.mono (ordConnected_Icc.uIcc_subset hu hv)).intervalIntegrable

theorem hasDerivAt_Q {u:ℝ} (hu:u∈Ioo (-(1:ℝ)/16) (1/16)):
    HasDerivAt Q (D u) u := by
  have hc:ContinuousOn D (Ioo (-(1:ℝ)/16) (1/16)) :=
    continuousOn_D.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_D (by norm_num) ⟨hu.1.le,hu.2.le⟩)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    ((hc u hu).continuousAt (isOpen_Ioo.mem_nhds hu))

theorem Q_eq_source_integral {u:ℝ} (hu:0≤u) (hmax:u≤1/16):
    Q u=∫v in (0:ℝ)..u,sourceD v := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with v
  intro hv
  rw [uIoc_of_le hu] at hv
  exact D_eq_sourceD (abs_le.mpr ⟨by linarith only [hv.1],hv.2.trans hmax⟩) hv.1.ne'

theorem exists_bound_D : ∃ C:ℝ,1≤C ∧
    ∀u∈Icc (-(1:ℝ)/16) (1/16),|D u|≤C := by
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn continuousOn_D
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro u hu
  exact (hC u hu).trans (le_max_left _ _)

theorem contDiffOn_Q : ContDiffOn ℝ 1 Q (Ioo (-(1:ℝ)/16) (1/16)) := by
  rw [show (1:ℕ∞ω)=0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun u hu=>(hasDerivAt_Q hu).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_D.mono Ioo_subset_Icc_self).congr (fun u hu=>(hasDerivAt_Q hu).deriv)

theorem exists_internal_bound : ∃ C:ℝ,1≤C ∧
    ∀p∈smallSaddleBox,∀r:ℝ,
      |coordinateRate p-lambda-D p.2.1*(coordinateRate p*p.2.1+r)|≤
        C*(|p.1-1|+|p.2.2|+|r|) := by
  obtain ⟨Ca,hCa,hRate⟩:=SourceSaddleRateDifference.exists_bound
  obtain ⟨Cd,hCd,hD⟩:=exists_bound_D
  refine ⟨(1+Cd)*Ca+Cd,by nlinarith,?_⟩
  intro p hp r
  let u:=p.2.1
  let p0:SourceSaddleRateDifference.Shape:=(1,u,0)
  have hU:|u|≤1/16 := abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩
  have hp0:p0∈smallSaddleBox := by refine ⟨?_,hp.2.1,?_⟩ <;> norm_num [p0]
  have hColumns:|SourceSaddleRateDifference.coefficientA p p0|+
      |SourceSaddleRateDifference.coefficientU p p0|+
      |SourceSaddleRateDifference.coefficientV p p0|≤Ca := (hRate p hp p0 hp0).2.1
  have hCA:|SourceSaddleRateDifference.coefficientA p p0|≤Ca := by
    linarith only [hColumns,abs_nonneg (SourceSaddleRateDifference.coefficientU p p0),
      abs_nonneg (SourceSaddleRateDifference.coefficientV p p0)]
  have hCV:|SourceSaddleRateDifference.coefficientV p p0|≤Ca := by
    linarith only [hColumns,abs_nonneg (SourceSaddleRateDifference.coefficientU p p0),
      abs_nonneg (SourceSaddleRateDifference.coefficientA p p0)]
  have hAg:|coordinateRate p-a u|≤Ca*(|p.1-1|+|p.2.2|) := by
    have he:=SourceSaddleRateDifference.column_difference hp hp0
    change coordinateRate p-a u=_ at he
    simp only [p0,u,sub_self,mul_zero,add_zero,sub_zero] at he
    rw [he]
    calc
      _ ≤ |SourceSaddleRateDifference.coefficientA p p0| * |p.1-1|+
          |SourceSaddleRateDifference.coefficientV p p0| * |p.2.2| := by
        simpa only [abs_mul] using abs_add_le
          (SourceSaddleRateDifference.coefficientA p p0*(p.1-1))
          (SourceSaddleRateDifference.coefficientV p p0*p.2.2)
      _ ≤ Ca*|p.1-1|+Ca*|p.2.2| := add_le_add
        (mul_le_mul_of_nonneg_right hCA (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hCV (abs_nonneg _))
      _ = _ := by ring
  have hd:|D u|≤Cd := hD u ⟨by linarith [(abs_le.mp hU).1],(abs_le.mp hU).2⟩
  have hDU:|D u*u|≤Cd := by
    rw [abs_mul]
    exact (mul_le_mul hd (hU.trans (by norm_num)) (abs_nonneg _) (by linarith)).trans_eq (mul_one Cd)
  have hf:|1-D u*u|≤1+Cd := by
    have hh:=abs_sub 1 (D u*u)
    rw [abs_one] at hh
    exact hh.trans (add_le_add le_rfl hDU)
  have hid:coordinateRate p-lambda-D u*(coordinateRate p*u+r)=
      (1-D u*u)*(coordinateRate p-a u)-D u*r := by
    have hc:=D_cancellation hU
    nlinarith only [hc]
  change |coordinateRate p-lambda-D u*(coordinateRate p*u+r)|≤_
  rw [hid]
  calc
    _ ≤ |1-D u*u| * |coordinateRate p-a u|+|D u| * |r| := by
      simpa only [abs_mul] using abs_sub ((1-D u*u)*(coordinateRate p-a u)) (D u*r)
    _ ≤ (1+Cd)*(Ca*(|p.1-1|+|p.2.2|))+Cd*|r| := add_le_add
      (mul_le_mul hf hAg (abs_nonneg _) (by linarith))
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    _ ≤ ((1+Cd)*Ca+Cd)*(|p.1-1|+|p.2.2|+|r|) := by
      nlinarith only [abs_nonneg (p.1-1),abs_nonneg p.2.2,abs_nonneg r,hCa,hCd,
        mul_nonneg (show 0≤(1+Cd)*Ca by positivity) (abs_nonneg r),
        mul_nonneg (show 0≤Cd by linarith) (abs_nonneg (p.1-1)),
        mul_nonneg (show 0≤Cd by linarith) (abs_nonneg p.2.2)]

end EulerLean.Vortex.SourceSectionDelayPrimitive
