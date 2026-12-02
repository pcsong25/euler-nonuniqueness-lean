import EulerLean.Vortex.SourceProjectedExteriorDifference
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Actual angle-free A/U/V projections of exterior fields

Source53–54. The genuine first three forward rows contain no logarithm
anchor. Projecting the existing uniform first/second forward bounds gives
actual shape-Jacobian variation on the full real-phase parameter box.
Both that variation and all four field evaluations are retained below.
This static statement supplies no Euler field bound, phase path or stop.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceShapeProjection
open Set FullChartSmooth

abbrev Shape := ℝ×ℝ×ℝ

def shapeMap (x:AxesOffset):Shape:=
  (Intrinsic.A x.1.1 x.1.2,ActualSaddle.U x.1.1 x.1.2,ActualSaddle.V x.1.1 x.1.2)

def jacobian (p:Parameters):AxesOffset→L[ℝ]Shape:=fderiv ℝ shapeMap (inverseTuple p)

def projected (p:Parameters) (H:Plane→Plane):Shape:=
  jacobian p (CenteredChart.axesCLM (fun i=>H (inverseConfiguration p i)))

/-- This identifies a fixed local derivative without differentiating its anchor. -/
theorem jacobian_eq_forward (θ₀:ℝ) (p:Parameters)
    (hp:inverseTuple p∈ForwardChart.domain θ₀):
    jacobian p=(ContinuousLinearMap.fst ℝ Shape (ℝ×Plane)).comp
      (fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)):=by
  have hD:HasFDerivAt shapeMap ((ContinuousLinearMap.fst ℝ Shape (ℝ×Plane)).comp
      (fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p))) (inverseTuple p):=
    ((ForwardChart.contDiffAt_forward θ₀ _ hp).differentiableAt (by norm_num)).hasFDerivAt.fst
  exact hD.fderiv

theorem projected_eq_forward (θ₀:ℝ) (p:Parameters) (H:Plane→Plane)
    (hp:inverseTuple p∈ForwardChart.domain θ₀):
    projected p H=((fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p))
      (CenteredChart.axesCLM (fun i=>H (inverseConfiguration p i)))).1:=by
  rw [projected,jacobian_eq_forward θ₀ p hp]
  rfl

theorem projected_add (p:Parameters) (H K:Plane→Plane):
    projected p (H+K)=projected p H+projected p K:=by
  unfold projected
  rw [show (fun i=>(H+K) (inverseConfiguration p i))=
    (fun i=>H (inverseConfiguration p i))+(fun i=>K (inverseConfiguration p i)) from rfl,
    map_add,map_add]

theorem projected_sub (p:Parameters) (H K:Plane→Plane):
    projected p (H-K)=projected p H-projected p K:=by
  unfold projected
  rw [show (fun i=>(H-K) (inverseConfiguration p i))=
    (fun i=>H (inverseConfiguration p i))-(fun i=>K (inverseConfiguration p i)) from rfl,
    map_sub,map_sub]

theorem projected_smul (p:Parameters) (a:ℝ) (H:Plane→Plane):
    projected p (a • H)=a • projected p H:=by
  unfold projected
  rw [show (fun i=>(a • H) (inverseConfiguration p i))=
    a • (fun i=>H (inverseConfiguration p i)) from rfl,map_smul,map_smul]

theorem projected_constant (p:Parameters) (c:Plane):projected p (fun _=>c)=0:=by
  have he:CenteredChart.axesCLM (fun _:Fin 4=>c)=0:=by
    change (((c-c)/(2:Plane),(c-c)/(2:Plane)),(c+c-c-c)/(2:Plane))=0
    simp
  simp only [projected,he,map_zero]

theorem projected_center (p:Parameters) (H:Plane→Plane):
    projected p (fun x=>H x-H 0)=projected p H:=by
  change projected p (H-(fun _=>H 0))=_
  rw [projected_sub,projected_constant,sub_zero]

/-- The actual angle-free first/Hessian bounds hold at every real phase. -/
theorem exists_shape_derivative_bound:∃Cf:ℝ,0<Cf ∧ ∀p:Parameters,
    p.1∈smallSaddleBox→‖p.2.2‖≤1/16→
    ContDiffAt ℝ (⊤:ℕ∞) shapeMap (inverseTuple p) ∧
    ‖fderiv ℝ shapeMap (inverseTuple p)‖+
      ‖fderiv ℝ (fderiv ℝ shapeMap) (inverseTuple p)‖≤Cf:=by
  obtain ⟨Cf,hCf,hForward⟩:=ForwardChart.source_box_forward_derivative_bound
  refine ⟨Cf,hCf,?_⟩
  intro p hp hξ
  have hθ:|p.2.1-p.2.1|≤Real.pi/8:=by simp only [sub_self,abs_zero];positivity
  have hDom:inverseTuple p∈ForwardChart.domain p.2.1:=
    ForwardChart.inverseTuple_mem_domain p.2.1 p
      ⟨smallSaddleBox_subset_inverseSaddleDomain hp,mem_univ _⟩ hθ
  have hSmooth:=ForwardChart.contDiffAt_forward p.2.1 _ hDom
  let pr:Parameters→L[ℝ]Shape:=ContinuousLinearMap.fst ℝ Shape (ℝ×Plane)
  have he:pr ∘ ForwardChart.forward p.2.1=shapeMap:=rfl
  have h₁:=pr.norm_iteratedFDeriv_comp_left (n:=1) hSmooth
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have h₂:=pr.norm_iteratedFDeriv_comp_left (n:=2) hSmooth
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  rw [he] at h₁ h₂
  simp only [norm_iteratedFDeriv_one] at h₁
  simp only [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at h₂
  refine ⟨hSmooth.fst,?_⟩
  calc
    _≤‖pr‖*(‖fderiv ℝ (ForwardChart.forward p.2.1) (inverseTuple p)‖+
      ‖fderiv ℝ (fderiv ℝ (ForwardChart.forward p.2.1)) (inverseTuple p)‖):=
      (add_le_add h₁ h₂).trans_eq (by ring)
    _≤1*(‖fderiv ℝ (ForwardChart.forward p.2.1) (inverseTuple p)‖+
      ‖fderiv ℝ (fderiv ℝ (ForwardChart.forward p.2.1)) (inverseTuple p)‖):=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ Shape (ℝ×Plane))
        (add_nonneg (norm_nonneg (fderiv ℝ (ForwardChart.forward p.2.1) (inverseTuple p)))
          (norm_nonneg (fderiv ℝ (fderiv ℝ (ForwardChart.forward p.2.1)) (inverseTuple p))))
    _≤Cf:=by simpa only [one_mul] using hForward p.2.1 p hp hθ hξ

/-- The full real-phase box controls actual Jacobian and field evaluation changes. -/
theorem exists_centered_bound:∃C:ℝ,0<C ∧ ∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    H 0=0→K 0=0→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    ‖projected p H-projected q K‖≤C*(M*‖p-q‖+D):=by
  obtain ⟨Cf,hCf,hForward⟩:=exists_shape_derivative_bound
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  obtain ⟨Cy,hCy,hConfig⟩:=exists_inverseConfiguration_uniform_derivative_bound
  let Ca:=‖CenteredChart.axesCLM‖
  let C:=max (Cf*Ca*(2*Ci+Cy)) (2*Cf*Ca)+1
  have hCa:0≤Ca:=norm_nonneg _
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p q H K M D hp hq hpξ hqξ hH0 hK0 hHD hHM hDiffD hDD
  let S:Set Parameters:=smallSaddleBox×ˢ((univ:Set ℝ)×ˢMetric.closedBall (0:Plane) (1/16))
  have hS:Convex ℝ S:=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      (convex_univ.prod (convex_closedBall _ _))
  have hpS:p∈S:=⟨hp,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS:q∈S:=⟨hq,mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hξ (a:Parameters) (ha:a∈S):‖a.2.2‖≤1/16:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a:Parameters) (ha:a∈S):a∈domain:=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  let J:Parameters→(AxesOffset→L[ℝ]Shape):=jacobian
  have hJ (a:Parameters) (ha:a∈S):‖J a‖≤Cf ∧ ‖fderiv ℝ J a‖≤Cf*Ci:=by
    have hF:=hForward a ha.1 (hξ a ha)
    have hI:=hInv a ha.1 (hξ a ha)
    have hFn:‖J a‖≤Cf:=by
      dsimp only [J,jacobian]
      exact (le_add_of_nonneg_right
        (norm_nonneg (fderiv ℝ (fderiv ℝ shapeMap) (inverseTuple a)))).trans hF.2
    have hFnn:‖fderiv ℝ (fderiv ℝ shapeMap) (inverseTuple a)‖≤Cf:=
      (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ shapeMap (inverseTuple a)))).trans hF.2
    have hIn:‖fderiv ℝ inverseTuple a‖≤Ci:=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a))).trans hI
    have hJet:=((hF.1.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
      (by norm_num)).hasFDerivAt.comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hFn,?_⟩
    change ‖fderiv ℝ (fderiv ℝ shapeMap ∘ inverseTuple) a‖≤Cf*Ci
    rw [hJet.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hFnn hIn (norm_nonneg _) hCf.le)
  have hJD (a:Parameters) (ha:a∈S):DifferentiableAt ℝ J a:=
    (((hForward a ha.1 (hξ a ha)).1.fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp))
  have hJL:‖J p-J q‖≤Cf*Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hJD (fun a ha=>(hJ a ha).2) hqS hpS
  have hCD (a : Parameters) (ha:a∈S) : DifferentiableAt ℝ inverseConfiguration a:=
    (contDiffAt_inverseConfiguration a (hDom a ha)).differentiableAt (by simp)
  have hCn (a : Parameters) (ha:a∈S) : ‖fderiv ℝ inverseConfiguration a‖≤Cy:=by
    have hh:=hConfig a ha.1 (hξ a ha)
    linarith only [hh,norm_nonneg (fderiv ℝ (fderiv ℝ inverseConfiguration) a)]
  have hCL : ‖inverseConfiguration p-inverseConfiguration q‖≤Cy*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hCD hCn hqS hpS
  -- Every box point, hence the full parameter segment, has every receiver
  -- in the closed spatial ball used for BOTH field mean-value estimates.
  have hPoints (a : Parameters) (ha:a∈S) (i:Fin 4) :
      inverseConfiguration a i∈Metric.closedBall (0:Plane) 2:=by
    have hA : |a.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.1.1],by linarith [ha.1.1.2]⟩
    have hU : |a.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.2.1.1],ha.1.2.1.2⟩
    have hV : |a.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.2.2.1],ha.1.2.2.2⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV (hξ a ha)).2.1 i
  have hz : (0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hM : 0≤M:=(norm_nonneg _).trans (hHM 0 hz)
  have hD : 0≤D:=(norm_nonneg _).trans (hDD 0 hz)
  let Hp : Fin 4 → Plane:=fun i=>H (inverseConfiguration p i)
  let Hq : Fin 4 → Plane:=fun i=>H (inverseConfiguration q i)
  let Kq : Fin 4 → Plane:=fun i=>K (inverseConfiguration q i)
  have hHp : ‖Hp‖≤2*M:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      hHD hHM hz (hPoints p hpS i)
    simpa only [hH0,sub_zero,mul_comm] using hh.trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp (hPoints p hpS i))) hM)
  have hHdiff : ‖Hp-Hq‖≤M*Cy*‖p-q‖:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      hHD hHM (hPoints q hqS i) (hPoints p hpS i)
    have hc : ‖inverseConfiguration p i-inverseConfiguration q i‖≤Cy*‖p-q‖:=
      (norm_le_pi_norm (inverseConfiguration p-inverseConfiguration q) i).trans hCL
    exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc hM)
  have hHK : ‖Hq-Kq‖≤2*D:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      hDiffD hDD hz (hPoints q hqS i)
    have hzero : (H-K) 0=0:=by simp only [Pi.sub_apply,hH0,hK0,sub_self]
    simpa only [Pi.sub_apply,hzero,sub_zero,mul_comm] using hh.trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp (hPoints q hqS i))) hD)
  have hsplit : J p (CenteredChart.axesCLM Hp)-J q (CenteredChart.axesCLM Kq)=
      (J p-J q) (CenteredChart.axesCLM Hp)+
        J q (CenteredChart.axesCLM (Hp-Hq))+J q (CenteredChart.axesCLM (Hq-Kq)):=by
    simp only [sub_apply,map_sub]
    exact (sub_add_sub_cancel _ _ _).symm.trans (by module)
  have hNorm : ‖J p (CenteredChart.axesCLM Hp)-J q (CenteredChart.axesCLM Kq)‖≤
      (Cf*Ci*‖p-q‖)*(Ca*(2*M))+Cf*(Ca*(M*Cy*‖p-q‖))+Cf*(Ca*(2*D)):=by
    rw [hsplit]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      apply add_le_add
      · exact ((J p-J q).le_opNorm _).trans (mul_le_mul hJL
          ((CenteredChart.axesCLM.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hHp hCa)) (norm_nonneg _) (by positivity))
      · exact ((J q).le_opNorm _).trans (mul_le_mul (hJ q hqS).1
          ((CenteredChart.axesCLM.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hHdiff hCa)) (norm_nonneg _) hCf.le)
    · exact ((J q).le_opNorm _).trans (mul_le_mul (hJ q hqS).1
        ((CenteredChart.axesCLM.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hHK hCa)) (norm_nonneg _) hCf.le)
  change ‖J p (CenteredChart.axesCLM Hp)-J q (CenteredChart.axesCLM Kq)‖≤_
  apply hNorm.trans
  have hα : Cf*Ca*(2*Ci+Cy)≤C:=
    (le_max_left _ _).trans (by dsimp only [C];linarith)
  have hβ : 2*Cf*Ca≤C:=
    (le_max_right _ _).trans (by dsimp only [C];linarith)
  calc
    _=(Cf*Ca*(2*Ci+Cy))*(M*‖p-q‖)+(2*Cf*Ca)*D:=by ring
    _≤C*(M*‖p-q‖)+C*D:=add_le_add
      (mul_le_mul_of_nonneg_right hα (mul_nonneg hM (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hβ hD)
    _=C*(M*‖p-q‖+D):=by ring
/-- Constants in both fields cancel; no common angle window is imposed. -/
theorem exists_bound:∃C:ℝ,0<C ∧ ∀(p q:Parameters)(H K:Plane→Plane)(M D:ℝ),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M)→
    (∀x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x)→
    (∀x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D)→
    ‖projected p H-projected q K‖≤C*(M*‖p-q‖+D):=by
  obtain ⟨C,hC,hBound⟩:=exists_centered_bound
  refine ⟨C,hC,?_⟩
  intro p q H K M D hp hq hpξ hqξ hHD hHM hD hDD
  let H₀:=fun x=>H x-H 0
  let K₀:=fun x=>K x-K 0
  have heq:H₀-K₀=fun x=>(H-K) x-((H-K) 0):=by
    funext x
    dsimp only [H₀,K₀,Pi.sub_apply]
    exact sub_sub_sub_comm _ _ _ _
  have hh:=hBound p q H₀ K₀ M D hp hq hpξ hqξ
    (sub_self _) (sub_self _) (fun x hx=>(hHD x hx).sub_const _)
    (fun x hx=>by simpa only [H₀,fderiv_sub_const] using hHM x hx)
    (fun x hx=>by rw [heq];exact (hD x hx).sub_const _)
    (fun x hx=>by rw [heq,fderiv_sub_const];exact hDD x hx)
  simpa only [H₀,K₀,projected_center] using hh

end EulerLean.Vortex.SourceShapeProjection
