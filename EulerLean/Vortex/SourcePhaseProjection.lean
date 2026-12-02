import EulerLean.Vortex.SourcePhaseRateDifference
import EulerLean.Vortex.SourceProjectedExteriorDifference

/-! Branch-independent actual angular projection. Source13,47,53–54.
The scalar covector is the genuine local-chart phase derivative wherever
its logs are defined. Endpoint reciprocal bounds and a GLOBAL parameter
box compare exterior projections for every real lifted phase. No phase
path, Euler jet, phase window or proportional PDE law is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourcePhaseProjection
open Set FullChartSmooth MeasureTheory

/-- The literal angular covector ignores the offset component. -/
def angular (q v:AxesOffset):ℝ:=((v.1.1/q.1.1).im+(v.1.2/q.1.2).im)/2

theorem angular_sub (q v w:AxesOffset):angular q (v-w)=angular q v-angular q w:=by
  simp only [angular,Prod.fst_sub,Prod.snd_sub,sub_div,Complex.sub_im]
  ring

theorem angular_add (q v w:AxesOffset):angular q (v+w)=angular q v+angular q w:=by
  simp only [angular,Prod.fst_add,Prod.snd_add,add_div,Complex.add_im]
  ring

theorem angular_smul (q v:AxesOffset) (r:ℝ):angular q (r • v)=r*angular q v:=by
  change (((r • v.1.1)/q.1.1).im+((r • v.1.2)/q.1.2).im)/2=r*angular q v
  simp only [angular,smul_div_assoc,Complex.smul_im,smul_eq_mul]
  ring

private theorem quotient_bound {z:Plane} (hz:(1:ℝ)/4≤‖z‖) (a:Plane):
    |(a/z).im|≤4*‖a‖:=by
  apply (Complex.abs_im_le_norm (a/z)).trans
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg a) (by norm_num : (0:ℝ)<1/4) hz).trans_eq (by ring)

/-- The genuine small-box axis lower bounds give the uniform covector norm. -/
theorem angular_bound (q v:AxesOffset) (hz:(1:ℝ)/4≤‖q.1.1‖) (hw:(1:ℝ)/4≤‖q.1.2‖):
    |angular q v|≤4*‖v‖:=by
  have hvz:‖v.1.1‖≤‖v‖:=(norm_fst_le v.1).trans (norm_fst_le v)
  have hvw:‖v.1.2‖≤‖v‖:=(norm_snd_le v.1).trans (norm_fst_le v)
  have ha:|(v.1.1/q.1.1).im|≤4*‖v‖:=
    (quotient_bound hz _).trans (mul_le_mul_of_nonneg_left hvz (by norm_num))
  have hb:|(v.1.2/q.1.2).im|≤4*‖v‖:=
    (quotient_bound hw _).trans (mul_le_mul_of_nonneg_left hvw (by norm_num))
  dsimp only [angular]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha hb)) (by norm_num)).trans_eq (by ring)

private theorem reciprocal_bound {z w:Plane} (hz:(1:ℝ)/4≤‖z‖) (hw:(1:ℝ)/4≤‖w‖):
    ‖z⁻¹-w⁻¹‖≤16*‖z-w‖:=by
  have hzp:0<‖z‖:=(by norm_num : (0:ℝ)<1/4).trans_le hz
  have hwp:0<‖w‖:=(by norm_num : (0:ℝ)<1/4).trans_le hw
  have hzi:‖z‖⁻¹≤4:=(inv_le_comm₀ hzp (by norm_num)).mpr (by norm_num; exact hz)
  have hwi:‖w‖⁻¹≤4:=(inv_le_comm₀ hwp (by norm_num)).mpr (by norm_num; exact hw)
  rw [inv_sub_inv' (norm_pos_iff.mp hzp) (norm_pos_iff.mp hwp),norm_mul,norm_mul,norm_inv,norm_inv,norm_sub_rev]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hzi (norm_nonneg _)) hwi
    (inv_nonneg.mpr hwp.le) (mul_nonneg (by norm_num) (norm_nonneg _))).trans_eq (by ring)

/-- Endpoint reciprocal comparison needs no segment of nonzero physical axes. -/
theorem angular_difference (q p v:AxesOffset)
    (hqz:(1:ℝ)/4≤‖q.1.1‖) (hqw:(1:ℝ)/4≤‖q.1.2‖)
    (hpz:(1:ℝ)/4≤‖p.1.1‖) (hpw:(1:ℝ)/4≤‖p.1.2‖):
    |angular q v-angular p v|≤16*‖q-p‖*‖v‖:=by
  have hTerm (a z w:Plane) (hz:(1:ℝ)/4≤‖z‖) (hw:(1:ℝ)/4≤‖w‖):
      |(a/z-a/w).im|≤16*‖z-w‖*‖a‖:=by
    have he:a/z-a/w=a*(z⁻¹-w⁻¹):=by simp only [div_eq_mul_inv,mul_sub]
    exact (Complex.abs_im_le_norm _).trans (by
      rw [he,norm_mul]
      exact (mul_le_mul_of_nonneg_left (reciprocal_bound hz hw) (norm_nonneg a)).trans_eq (by ring))
  have hz:‖q.1.1-p.1.1‖≤‖q-p‖:=(norm_fst_le (q-p).1).trans (norm_fst_le (q-p))
  have hw:‖q.1.2-p.1.2‖≤‖q-p‖:=(norm_snd_le (q-p).1).trans (norm_fst_le (q-p))
  have hvz:‖v.1.1‖≤‖v‖:=(norm_fst_le v.1).trans (norm_fst_le v)
  have hvw:‖v.1.2‖≤‖v‖:=(norm_snd_le v.1).trans (norm_fst_le v)
  have hA:|(v.1.1/q.1.1-v.1.1/p.1.1).im|≤16*‖q-p‖*‖v‖:=
    (hTerm _ _ _ hqz hpz).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hz (by norm_num)) hvz (norm_nonneg _) (by positivity))
  have hB:|(v.1.2/q.1.2-v.1.2/p.1.2).im|≤16*‖q-p‖*‖v‖:=
    (hTerm _ _ _ hqw hpw).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hw (by norm_num)) hvw (norm_nonneg _) (by positivity))
  have he:angular q v-angular p v=
      ((v.1.1/q.1.1-v.1.1/p.1.1).im+(v.1.2/q.1.2-v.1.2/p.1.2).im)/2:=by
    simp only [angular,Complex.sub_im]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hA hB)) (by norm_num)).trans_eq (by ring)

/-- This identifies an actual local derivative, without differentiating an anchor. -/
theorem angular_eq_phase_slot (θ₀:ℝ) (q v:AxesOffset) (hq:q∈ForwardChart.domain θ₀):
    angular q v=(fderiv ℝ (ForwardChart.forward θ₀) q v).2.1:=by
  let curve:=fun t:ℝ=>q+t • v
  have hc:HasDerivAt curve v 0:=by
    simpa only [curve,one_smul,id_eq] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hc0:curve 0=q:=by simp only [curve,zero_smul,add_zero]
  have hF:HasFDerivAt (ForwardChart.forward θ₀) (fderiv ℝ (ForwardChart.forward θ₀) q) (curve 0):=by
    rw [hc0]
    exact ((ForwardChart.contDiffAt_forward θ₀ q hq).differentiableAt (by norm_num)).hasFDerivAt
  let pr:Parameters→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ Plane |>.comp
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ×ℝ) (ℝ×Plane))
  have hFD:=pr.hasFDerivAt.comp_hasDerivAt 0 (hF.comp_hasDerivAt 0 hc)
  have hz:=ForwardChart.hasDerivAt_normalizedAngle (hc.fst.fst)
    (by simpa only [hc0] using hq.2.1)
  have hw:=ForwardChart.hasDerivAt_normalizedAngle (hc.fst.snd)
    (by simpa only [hc0] using hq.2.2)
  have ha:=((hz.add hw).div_const 2)
  have hAngular:HasDerivAt (fun t=>(ForwardChart.forward θ₀ (curve t)).2.1) (angular q v) 0:=by
    simpa only [angular,hc0,ForwardChart.forward,ForwardChart.meanAngle,Pi.add_apply] using! ha
  exact hAngular.unique (by
    simpa only [pr,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',Function.comp_def] using! hFD)

private theorem axis_bounds (p:Parameters) (hp:p.1∈smallSaddleBox):
    (1:ℝ)/4≤‖(inverseTuple p).1.1‖ ∧ (1:ℝ)/4≤‖(inverseTuple p).1.2‖:=by
  have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩
  have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith [hp.2.2.1],hp.2.2.2⟩
  obtain ⟨_,_,hz,hw,_,_⟩:=ChartBounds.fromSaddle_pair_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1 hA hU hV
  simp only [norm_mul,Complex.norm_ofNat] at hz hw
  exact ⟨by change (1:ℝ)/4≤‖(Reconstruction.fromSaddle _ _ _ _).1‖;linarith only [hz],
    by change (1:ℝ)/4≤‖(Reconstruction.fromSaddle _ _ _ _).2‖;linarith only [hw]⟩

/-- Actual exterior phase projection at all real lifted orientations. -/
def projected (p:Parameters) (H:Plane→Plane):ℝ:=
  angular (inverseTuple p) (CenteredChart.axesCLM (fun i=>H (inverseConfiguration p i)))

/-- No common local anchor or phase window is assumed in this static comparison. -/
theorem exists_bound:∃C:ℝ,0<C ∧ ∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    |projected p H-projected q K|≤C*(M*‖p-q‖+D):=by
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  obtain ⟨Cy,hCy,hConfig⟩:=exists_inverseConfiguration_uniform_derivative_bound
  let Ca:=‖CenteredChart.axesCLM‖
  let C:=max (Ca*(32*Ci+4*Cy)) (8*Ca)+1
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p q H K M D hp hq hpξ hqξ hHD hHM hDD hD
  let S:Set Parameters:=smallSaddleBox×ˢ((Set.univ:Set ℝ)×ˢMetric.closedBall (0:Plane) (1/16))
  have hS:Convex ℝ S:=((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
    (convex_univ.prod (convex_closedBall _ _))
  have hpS:p∈S:=⟨hp,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS:q∈S:=⟨hq,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hξ (a:Parameters) (ha:a∈S):‖a.2.2‖≤1/16:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a:Parameters) (ha:a∈S):a∈domain:=⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  have hID (a:Parameters) (ha:a∈S):DifferentiableAt ℝ inverseTuple a:=
    (contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)
  have hIN (a:Parameters) (ha:a∈S):‖fderiv ℝ inverseTuple a‖≤Ci:=by
    have hh:=hInv a ha.1 (hξ a ha)
    linarith only [hh,norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a)]
  have hIL:‖inverseTuple p-inverseTuple q‖≤Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hID hIN hqS hpS
  have hCD (a:Parameters) (ha:a∈S):DifferentiableAt ℝ inverseConfiguration a:=
    (contDiffAt_inverseConfiguration a (hDom a ha)).differentiableAt (by simp)
  have hCN (a:Parameters) (ha:a∈S):‖fderiv ℝ inverseConfiguration a‖≤Cy:=by
    have hh:=hConfig a ha.1 (hξ a ha)
    linarith only [hh,norm_nonneg (fderiv ℝ (fderiv ℝ inverseConfiguration) a)]
  have hCL:‖inverseConfiguration p-inverseConfiguration q‖≤Cy*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hCD hCN hqS hpS
  have hPoint (a:Parameters) (ha:a∈S) (i:Fin 4):inverseConfiguration a i∈Metric.closedBall (0:Plane) 2:=by
    have hA:|a.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.1.1],by linarith [ha.1.1.2]⟩
    have hU:|a.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.2.1.1],ha.1.2.1.2⟩
    have hV:|a.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.2.2.1],ha.1.2.2.2⟩
    simpa only [inverseConfiguration,Metric.mem_closedBall,dist_zero_right] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV (hξ a ha)).2.1 i
  have hz:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hM:0≤M:=(norm_nonneg _).trans (hHM 0 hz)
  have hD0:0≤D:=(norm_nonneg _).trans (hD 0 hz)
  let Hp:=fun i=>H (inverseConfiguration p i)-H 0
  let Hq:=fun i=>H (inverseConfiguration q i)-H 0
  let Kq:=fun i=>K (inverseConfiguration q i)-K 0
  have hHp:‖Hp‖≤2*M:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact ((convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le hHD hHM hz (hPoint p hpS i)).trans
      (by
        simpa only [dist_eq_norm,sub_zero,mul_comm] using mul_le_mul_of_nonneg_left
          (Metric.mem_closedBall.mp (hPoint p hpS i)) hM)
  have hHdiff:‖Hp-Hq‖≤M*Cy*‖p-q‖:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le hHD hHM
      (hPoint q hqS i) (hPoint p hpS i)
    have he:Hp i-Hq i=H (inverseConfiguration p i)-H (inverseConfiguration q i):=by
      dsimp only [Hp,Hq];exact sub_sub_sub_cancel_right _ _ _
    rw [Pi.sub_apply,he]
    exact hh.trans (by
      simpa only [mul_assoc,Pi.sub_apply] using mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (inverseConfiguration p-inverseConfiguration q) i).trans hCL) hM)
  have hHK:‖Hq-Kq‖≤2*D:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le hDD hD hz (hPoint q hqS i)
    have he:Hq i-Kq i=(H-K) (inverseConfiguration q i)-(H-K) 0:=by
      dsimp only [Hq,Kq,Pi.sub_apply];exact sub_sub_sub_comm _ _ _ _
    rw [Pi.sub_apply,he]
    exact hh.trans (by
      simpa only [dist_eq_norm,sub_zero,mul_comm] using mul_le_mul_of_nonneg_left
        (Metric.mem_closedBall.mp (hPoint q hqS i)) hD0)
  have hAxesConst (c:Plane):CenteredChart.axesCLM (fun _:Fin 4=>c)=0:=by
    change (((c-c)/(2:Plane),(c-c)/(2:Plane)),(c+c-c-c)/(2:Plane))=0
    simp
  have hCenter (a:Parameters) (F:Plane→Plane):projected a F=
      angular (inverseTuple a) (CenteredChart.axesCLM (fun i=>F (inverseConfiguration a i)-F 0)):=by
    dsimp only [projected]
    rw [show (fun i=>F (inverseConfiguration a i)-F 0)=(fun i=>F (inverseConfiguration a i))-(fun _=>F 0) from rfl,
      map_sub,hAxesConst,sub_zero]
  rw [hCenter p H,hCenter q K]
  have he:angular (inverseTuple p) (CenteredChart.axesCLM Hp)-angular (inverseTuple q) (CenteredChart.axesCLM Kq)=
      (angular (inverseTuple p) (CenteredChart.axesCLM Hp)-angular (inverseTuple q) (CenteredChart.axesCLM Hp))+
      angular (inverseTuple q) (CenteredChart.axesCLM (Hp-Hq))+
      angular (inverseTuple q) (CenteredChart.axesCLM (Hq-Kq)):=by
    simp only [map_sub,angular_sub]
    ring
  rw [he]
  have ha:=axis_bounds p hp
  have hb:=axis_bounds q hq
  have hOp (f:Fin 4→Plane):‖CenteredChart.axesCLM f‖≤Ca*‖f‖:=CenteredChart.axesCLM.le_opNorm f
  have h1:|angular (inverseTuple p) (CenteredChart.axesCLM Hp)-angular (inverseTuple q) (CenteredChart.axesCLM Hp)|≤
      16*(Ci*‖p-q‖)*(Ca*(2*M)):=
    (angular_difference _ _ _ ha.1 ha.2 hb.1 hb.2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hIL (by norm_num))
        ((hOp Hp).trans (mul_le_mul_of_nonneg_left hHp (norm_nonneg _))) (norm_nonneg _) (by positivity))
  have h2:|angular (inverseTuple q) (CenteredChart.axesCLM (Hp-Hq))|≤4*(Ca*(M*Cy*‖p-q‖)):=
    (angular_bound _ _ hb.1 hb.2).trans (mul_le_mul_of_nonneg_left
      ((hOp _).trans (mul_le_mul_of_nonneg_left hHdiff (norm_nonneg _))) (by norm_num))
  have h3:|angular (inverseTuple q) (CenteredChart.axesCLM (Hq-Kq))|≤4*(Ca*(2*D)):=
    (angular_bound _ _ hb.1 hb.2).trans (mul_le_mul_of_nonneg_left
      ((hOp _).trans (mul_le_mul_of_nonneg_left hHK (norm_nonneg _))) (by norm_num))
  have hMain:|(angular (inverseTuple p) (CenteredChart.axesCLM Hp)-angular (inverseTuple q) (CenteredChart.axesCLM Hp))+
      angular (inverseTuple q) (CenteredChart.axesCLM (Hp-Hq))+
      angular (inverseTuple q) (CenteredChart.axesCLM (Hq-Kq))|≤
        16*(Ci*‖p-q‖)*(Ca*(2*M))+4*(Ca*(M*Cy*‖p-q‖))+4*(Ca*(2*D)):=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (add_le_add (add_le_add h1 h2) h3)
  apply hMain.trans
  have hα:Ca*(32*Ci+4*Cy)≤C:=(le_max_left _ _).trans (by dsimp only [C];linarith)
  have hβ:8*Ca≤C:=(le_max_right _ _).trans (by dsimp only [C];linarith)
  calc
    _=(Ca*(32*Ci+4*Cy))*(M*‖p-q‖)+(8*Ca)*D:=by ring
    _≤C*(M*‖p-q‖)+C*D:=add_le_add
      (mul_le_mul_of_nonneg_right hα (mul_nonneg hM (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hβ hD0)
    _=C*(M*‖p-q‖+D):=by ring

end EulerLean.Vortex.SourcePhaseProjection
