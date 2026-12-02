import EulerLean.Vortex.CenteredChart
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual source-coordinate projections of exterior-field differences

Source PDF p.53, Proposition5.5 and its projected exterior terms. The
literal functional includes BOTH the actual forward-chart Jacobian and
the evaluated field at the actual reconstructed four-point configuration.
One constant is chosen before all common anchors, configurations and fields.

The full convex parameter box lies in the genuine smooth chart domain;
its reconstruction lies in the SAME closed spatial ball of radius2,
including every segment endpoint. Actual chain-rule derivative bounds
precede parameter MVT, and actual spatial derivative bounds precede spatial
MVT. The proof retains Jacobian variation as well as evaluation variation.
Constants cancel exactly, so no field value at the origin is prescribed.

This is a static calculus estimate. It does not derive the proportional
relative hierarchy field bound, lower-patch agreement propagation, weighted
source(5.22), a phase path, a crossing or an Euler evolution. No time
smoothness or supplied projection/jet estimate is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceProjectedExteriorDifference
open Set FullChartSmooth

/-- Actual unstable-coordinate projection, including the actual chart Jacobian. -/
def projected (θ₀ : ℝ) (p : Parameters) (H : Plane → Plane) : ℝ :=
  ((fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p))
    (CenteredChart.axesCLM (fun i => H (inverseConfiguration p i)))).1.2.1

theorem projected_add (θ₀ : ℝ) (p : Parameters) (H K : Plane → Plane) :
    projected θ₀ p (H+K)=projected θ₀ p H+projected θ₀ p K := by
  unfold projected
  rw [show (fun i=> (H+K) (inverseConfiguration p i))=
    (fun i=>H (inverseConfiguration p i))+(fun i=>K (inverseConfiguration p i)) from rfl,
    map_add,map_add]
  rfl

theorem projected_constant (θ₀ : ℝ) (p : Parameters) (c : Plane) :
    projected θ₀ p (fun _=>c)=0 := by
  have he : CenteredChart.axesCLM (fun _ : Fin 4=>c)=0 := by
    change (((c-c)/(2:Plane),(c-c)/(2:Plane)),(c+c-c-c)/(2:Plane))=0
    simp
  simp only [projected,he,map_zero]
  rfl

theorem projected_smul (θ₀ : ℝ) (p : Parameters) (a : ℝ) (H : Plane → Plane) :
    projected θ₀ p (a • H)=a*projected θ₀ p H := by
  unfold projected
  rw [show (fun i=> (a • H) (inverseConfiguration p i))=
    a • (fun i=>H (inverseConfiguration p i)) from rfl,map_smul,map_smul]
  rfl

theorem projected_sub (θ₀ : ℝ) (p : Parameters) (H K : Plane → Plane) :
    projected θ₀ p (H-K)=projected θ₀ p H-projected θ₀ p K := by
  unfold projected
  rw [show (fun i=> (H-K) (inverseConfiguration p i))=
    (fun i=>H (inverseConfiguration p i))-(fun i=>K (inverseConfiguration p i)) from rfl,
    map_sub,map_sub]
  rfl

theorem projected_center (θ₀ : ℝ) (p : Parameters) (H : Plane → Plane) :
    projected θ₀ p (fun x=>H x-H 0)=projected θ₀ p H := by
  change projected θ₀ p (H-(fun _=>H 0))=_
  rw [projected_sub,projected_constant,sub_zero]

/-- One common source box controls BOTH the evaluation and chart-Jacobian changes. -/
theorem exists_anchored_bound : ∃ C : ℝ, 0<C ∧ ∀ (θ₀ : ℝ) (p q : Parameters)
    (H K : Plane → Plane) (M D : ℝ),
    p.1∈smallSaddleBox → q.1∈smallSaddleBox →
    |p.2.1-θ₀|≤Real.pi/8 → |q.2.1-θ₀|≤Real.pi/8 →
    ‖p.2.2‖≤1/16 → ‖q.2.2‖≤1/16 → H 0=0 → K 0=0 →
    (∀ x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x) →
    (∀ x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M) →
    (∀ x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x) →
    (∀ x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D) →
    |projected θ₀ p H-projected θ₀ q K|≤C*(M*‖p-q‖+D) := by
  obtain ⟨Cf,hCf,hForward⟩:=ForwardChart.source_box_forward_derivative_bound
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  obtain ⟨Cy,hCy,hConfig⟩:=exists_inverseConfiguration_uniform_derivative_bound
  let Ca:=‖CenteredChart.axesCLM‖
  let C:=max (Cf*Ca*(2*Ci+Cy)) (2*Cf*Ca)+1
  have hCa : 0≤Ca:=norm_nonneg _
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro θ₀ p q H K M D hp hq hpθ hqθ hpξ hqξ hH0 hK0 hHD hHM hDiffD hDD
  let S : Set Parameters:=smallSaddleBox ×ˢ
    (Icc (θ₀-Real.pi/8) (θ₀+Real.pi/8) ×ˢ Metric.closedBall (0:Plane) (1/16))
  have hS : Convex ℝ S:=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      ((convex_Icc _ _).prod (convex_closedBall _ _))
  have hpS : p∈S:=⟨hp,⟨by linarith [(abs_le.mp hpθ).1],by linarith [(abs_le.mp hpθ).2]⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS : q∈S:=⟨hq,⟨by linarith [(abs_le.mp hqθ).1],by linarith [(abs_le.mp hqθ).2]⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hθ (a : Parameters) (ha:a∈S) : |a.2.1-θ₀|≤Real.pi/8:=by
    exact abs_le.mpr ⟨by linarith [ha.2.1.1],by linarith [ha.2.1.2]⟩
  have hξ (a : Parameters) (ha:a∈S) : ‖a.2.2‖≤1/16:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a : Parameters) (ha:a∈S) : a∈domain:=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  have hForDom (a : Parameters) (ha:a∈S) : inverseTuple a∈ForwardChart.domain θ₀:=
    LocalChart.physical_subset_forwardDomain θ₀
      (LocalChart.inverseTuple_mem_physicalDomain θ₀ a
        (LocalChart.source_box_mem_parameterDomain θ₀ a ha.1 (hθ a ha)))
  -- The actual Jacobian varies along the entire common parameter box.
  let J : Parameters → (AxesOffset →L[ℝ] Parameters):=
    fun a=>fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple a)
  have hJ (a : Parameters) (ha:a∈S) :
      ‖J a‖≤Cf ∧ ‖fderiv ℝ J a‖≤Cf*Ci:=by
    have hF:=hForward θ₀ a ha.1 (hθ a ha) (hξ a ha)
    have hI:=hInv a ha.1 (hξ a ha)
    have hFn : ‖J a‖≤Cf:=by
      dsimp only [J]
      linarith only [hF,norm_nonneg (fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (inverseTuple a))]
    have hFnn : ‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (inverseTuple a)‖≤Cf:=by
      linarith only [hF,norm_nonneg (J a)]
    have hIn : ‖fderiv ℝ inverseTuple a‖≤Ci:=by
      linarith only [hI,norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a)]
    have hJet:=(((ForwardChart.contDiffAt_forward θ₀ _ (hForDom a ha)).fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).hasFDerivAt.comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hFn,?_⟩
    change ‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀) ∘ inverseTuple) a‖≤Cf*Ci
    rw [hJet.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hFnn hIn (norm_nonneg _) hCf.le)
  have hJD (a : Parameters) (ha:a∈S) : DifferentiableAt ℝ J a:=
    (((ForwardChart.contDiffAt_forward θ₀ _ (hForDom a ha)).fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp))
  have hJL : ‖J p-J q‖≤Cf*Ci*‖p-q‖:=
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
  have hProj : |projected θ₀ p H-projected θ₀ q K|≤
      ‖J p (CenteredChart.axesCLM Hp)-J q (CenteredChart.axesCLM Kq)‖:=by
    change ‖(J p (CenteredChart.axesCLM Hp)-J q (CenteredChart.axesCLM Kq)).1.2.1‖≤_
    exact (norm_fst_le _).trans ((norm_snd_le _).trans (norm_fst_le _))
  apply hProj.trans (hNorm.trans ?_)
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


/-- Constants in either field cancel. Only actual derivative bounds on the common
closed spatial ball are needed in the resulting comparison. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧ ∀ (θ₀ : ℝ) (p q : Parameters)
    (H K : Plane → Plane) (M D : ℝ),
    p.1∈smallSaddleBox → q.1∈smallSaddleBox →
    |p.2.1-θ₀|≤Real.pi/8 → |q.2.1-θ₀|≤Real.pi/8 →
    ‖p.2.2‖≤1/16 → ‖q.2.2‖≤1/16 →
    (∀ x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ H x) →
    (∀ x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ H x‖≤M) →
    (∀ x∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (H-K) x) →
    (∀ x∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (H-K) x‖≤D) →
    |projected θ₀ p H-projected θ₀ q K|≤C*(M*‖p-q‖+D) := by
  obtain ⟨C,hC,hBound⟩:=exists_anchored_bound
  refine ⟨C,hC,?_⟩
  intro θ₀ p q H K M D hp hq hpθ hqθ hpξ hqξ hHD hHM hD hDD
  let H₀:=fun x=>H x-H 0
  let K₀:=fun x=>K x-K 0
  have heq : H₀-K₀=fun x=>(H-K) x-((H-K) 0):=by
    funext x
    dsimp only [H₀,K₀,Pi.sub_apply]
    exact sub_sub_sub_comm _ _ _ _
  have hh:=hBound θ₀ p q H₀ K₀ M D hp hq hpθ hqθ hpξ hqξ
    (sub_self _) (sub_self _) (fun x hx=>(hHD x hx).sub_const _)
    (fun x hx=>by simpa only [H₀,fderiv_sub_const] using hHM x hx)
    (fun x hx=>by rw [heq];exact (hD x hx).sub_const _)
    (fun x hx=>by rw [heq,fderiv_sub_const];exact hDD x hx)
  simpa only [H₀,K₀,projected_center] using hh

end EulerLean.Vortex.SourceProjectedExteriorDifference
