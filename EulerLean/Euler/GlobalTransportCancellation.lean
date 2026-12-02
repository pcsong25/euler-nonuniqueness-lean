import EulerLean.Euler.ConvectionIntegration
import EulerLean.Patch.EnergyCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Genuine whole-plane transport cancellation with integrable flux

Source PDF pp.86–87, the global integration-by-parts prerequisite for the
relative kinetic-energy estimate. An actual C1 scalar and C1 divergence-free
field have zero integrated material derivative when BOTH that derivative
and the absolute flux |f| |u| are genuinely integrable. The scalar need not
be integrable or compactly supported, and the field need not be bounded.

The actual common radial cutoffs have derivative bounded by C/R. Their
boundary terms are absolutely integrable before the compact-test identity
is split. Dominated convergence passes the interior term to the plane;
the true finite absolute flux makes the boundary term tend to zero.

The bounded-field corollary derives its flux certificate from f in L1.
The kinetic-energy corollary derives ALL required product integrabilities
from w and its actual derivative in L2 and an actual bounded advecting
field. A separate polarized identity preserves both integrability guards.
No global L2 membership of the advecting field, decay assumption, assigned
integration-by-parts formula, relative PDE or energy law is supplied.
The rough spatial passage and relative uniqueness estimate remain separate.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.GlobalTransportCancellation
open Set Filter MeasureTheory
open scoped Topology

/-- Finite absolute flux makes the genuine cutoff boundary term vanish. -/
theorem integral_eq_zero {f : Plane → ℝ} {u : Plane → Plane}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u)
    (hFlux : Integrable (fun x => ‖f x‖*‖u x‖) volume)
    (hDif : Integrable (fun x => fderiv ℝ f x (u x)) volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap=0) :
    (∫ x, fderiv ℝ f x (u x))=0 := by
  obtain ⟨C,hC,hD⟩ := Patch.EnergyCutoff.exists_uniform_derivative_bound
  have hDc : Continuous (fun x => fderiv ℝ f x (u x)) :=
    (hf.continuous_fderiv (by simp)).clm_apply hu.continuous
  have hcutI (R : ℝ) : Integrable (fun x => Patch.EnergyCutoff.cutoff R x*fderiv ℝ f x (u x)) volume := by
    apply hDif.norm.mono' ((Patch.EnergyCutoff.contDiff_cutoff R).continuous.mul hDc).aestronglyMeasurable
    filter_upwards [] with x
    simp only [Pi.mul_apply]
    rw [norm_mul,Real.norm_of_nonneg (Patch.EnergyCutoff.nonneg R x)]
    exact (mul_le_mul_of_nonneg_right (Patch.EnergyCutoff.le_one R x) (norm_nonneg _)).trans_eq (one_mul _)
  have hpoint (R : ℝ) (hR : 0<R) (x : Plane) :
      ‖f x * fderiv ℝ (Patch.EnergyCutoff.cutoff R) x (u x)‖ ≤ (C/R)*(‖f x‖*‖u x‖) := by
    rw [norm_mul]
    have hd : ‖fderiv ℝ (Patch.EnergyCutoff.cutoff R) x (u x)‖ ≤ C/R*‖u x‖ :=
      ((fderiv ℝ (Patch.EnergyCutoff.cutoff R) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hD R hR x) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (by ring)
  have hbI (R : ℝ) (hR : 0<R) :
      Integrable (fun x => f x * fderiv ℝ (Patch.EnergyCutoff.cutoff R) x (u x)) volume := by
    have hm := hf.continuous.mul
      (((Patch.EnergyCutoff.contDiff_cutoff R).continuous_fderiv (by simp)).clm_apply hu.continuous)
    exact (hFlux.const_mul (C/R)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall (hpoint R hR))
  have hz (R : ℝ) (hR : 0<R) :
      (∫ x, Patch.EnergyCutoff.cutoff R x*fderiv ℝ f x (u x)) =
        -(∫ x, f x*fderiv ℝ (Patch.EnergyCutoff.cutoff R) x (u x)) := by
    have hcut : ContDiff ℝ 1 (Patch.EnergyCutoff.cutoff R) :=
      (Patch.EnergyCutoff.contDiff_cutoff R).of_le (by simp)
    have he := (ConvectionIntegration.integral_fderiv_apply_velocity_eq_zero
      (hcut.mul hf) hu (Patch.EnergyCutoff.hasCompactSupport_cutoff hR).mul_right hdiv).2
    have hfd (x : Plane) : fderiv ℝ (fun y => Patch.EnergyCutoff.cutoff R y*f y) x (u x) =
        Patch.EnergyCutoff.cutoff R x*fderiv ℝ f x (u x)+
          f x*fderiv ℝ (Patch.EnergyCutoff.cutoff R) x (u x) := by
      rw [fderiv_fun_mul (hcut.differentiable (by simp) x) (hf.differentiable (by simp) x)]
      simp only [add_apply,smul_apply,smul_eq_mul]
    simp_rw [hfd] at he
    rw [integral_add (hcutI R) (hbI R hR)] at he
    linarith
  let S : ℕ → ℝ := fun n => (n : ℝ)+1
  have hS (n : ℕ) : 0<S n := by dsimp only [S]; positivity
  have hSinf : Tendsto S atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hleft : Tendsto (fun n => ∫ x, Patch.EnergyCutoff.cutoff (S n) x*fderiv ℝ f x (u x))
      atTop (𝓝 (∫ x, fderiv ℝ f x (u x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ f x (u x)‖)
      (fun n => (hcutI (S n)).aestronglyMeasurable) hDif.norm
    · intro n
      filter_upwards [] with x
      rw [norm_mul,Real.norm_of_nonneg (Patch.EnergyCutoff.nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (Patch.EnergyCutoff.le_one _ _) (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [] with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hSinf.eventually_ge_atTop ‖x‖] with n hn
      rw [Patch.EnergyCutoff.one_of_norm_le (hS n) hn,one_mul]
  have hb (n : ℕ) : ‖∫ x, f x*fderiv ℝ (Patch.EnergyCutoff.cutoff (S n)) x (u x)‖ ≤
      (C/S n) * ∫ x, ‖f x‖*‖u x‖ := by
    calc
      _ ≤ ∫ x, ‖f x*fderiv ℝ (Patch.EnergyCutoff.cutoff (S n)) x (u x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (C/S n)*(‖f x‖*‖u x‖) :=
        integral_mono (hbI _ (hS n)).norm (hFlux.const_mul _) (hpoint _ (hS n))
      _ = _ := integral_const_mul _ _
  have hmajor : Tendsto (fun n => (C/S n) * ∫ x, ‖f x‖*‖u x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero,zero_mul] using
      ((tendsto_inv_atTop_zero.comp hSinf).const_mul C).mul_const (∫ x, ‖f x‖*‖u x‖)
  have hright := squeeze_zero_norm hb hmajor
  have hzero := hright.neg
  simp only [neg_zero] at hzero
  have heq : (fun n => ∫ x, Patch.EnergyCutoff.cutoff (S n) x*fderiv ℝ f x (u x)) =
      (fun n => -(∫ x, f x*fderiv ℝ (Patch.EnergyCutoff.cutoff (S n)) x (u x))) :=
    funext fun n => hz (S n) (hS n)
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hzero

/-- The elementary bounded-field specialization derives the flux integrability. -/
theorem integral_eq_zero_of_bounded {f : Plane → ℝ} {u : Plane → Plane}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 u)
    (hfi : Integrable f volume) {U : ℝ} (hU : ∀ x, ‖u x‖ ≤ U)
    (hDif : Integrable (fun x => fderiv ℝ f x (u x)) volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap=0) :
    (∫ x, fderiv ℝ f x (u x))=0 := by
  apply integral_eq_zero hf hu _ hDif hdiv
  apply (hfi.norm.mul_const U).mono' (hf.continuous.norm.mul hu.continuous.norm).aestronglyMeasurable
  filter_upwards [] with x
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _)

/-- Genuine L2 Holder products justify kinetic transport cancellation globally. -/
theorem kinetic_integral_eq_zero {w u : Plane → Plane}
    (hw : ContDiff ℝ 1 w) (hu : ContDiff ℝ 1 u)
    (hw2 : MemLp w 2 volume) (hDw2 : MemLp (fderiv ℝ w) 2 volume)
    {U : ℝ} (hU : ∀ x, ‖u x‖ ≤ U)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap=0) :
    Integrable (fun x => inner ℝ (w x) (fderiv ℝ w x (u x))) volume ∧
    (∫ x, inner ℝ (w x) (fderiv ℝ w x (u x)))=0 := by
  have huTop : MemLp u ⊤ volume :=
    memLp_top_of_bound hu.continuous.aestronglyMeasurable U (Eventually.of_forall hU)
  have hd : MemLp (fun x => fderiv ℝ w x (u x)) 2 volume :=
    (ContinuousLinearMap.apply ℝ Plane).memLp_of_bilin 2 huTop hDw2
  have hI : Integrable (fun x => inner ℝ (w x) (fderiv ℝ w x (u x))) volume := by
    exact memLp_one_iff_integrable.mp ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).memLp_of_bilin 1 hw2 hd)
  have he (x : Plane) : fderiv ℝ (PlanarConvection.kineticEnergy w) x (u x) =
      inner ℝ (w x) (fderiv ℝ w x (u x)) := by
    rw [(PlanarConvection.hasFDerivAt_kineticEnergy (hw.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hf : ContDiff ℝ 1 (PlanarConvection.kineticEnergy w) := by
    exact (contDiff_norm_sq ℝ).comp hw |>.div_const 2
  have hfi : Integrable (PlanarConvection.kineticEnergy w) volume :=
    (memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable |>.mp hw2).div_const 2
  refine ⟨hI,?_⟩
  have hz := integral_eq_zero_of_bounded hf hu hfi hU (hI.congr (Eventually.of_forall fun x => (he x).symm)) hdiv
  simpa only [he] using hz

/-- Actual product differentiation and the finite-flux theorem give polarized integration by parts. -/
theorem inner_integration_by_parts {a b u : Plane → Plane}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hu : ContDiff ℝ 1 u)
    (hFlux : Integrable (fun x => ‖inner ℝ (a x) (b x)‖*‖u x‖) volume)
    (hleft : Integrable (fun x => inner ℝ (fderiv ℝ a x (u x)) (b x)) volume)
    (hright : Integrable (fun x => inner ℝ (a x) (fderiv ℝ b x (u x))) volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ u x).toLinearMap=0) :
    (∫ x, inner ℝ (fderiv ℝ a x (u x)) (b x)) =
      -(∫ x, inner ℝ (a x) (fderiv ℝ b x (u x))) := by
  have he (x : Plane) : fderiv ℝ (fun y => inner ℝ (a y) (b y)) x (u x) =
      inner ℝ (fderiv ℝ a x (u x)) (b x) + inner ℝ (a x) (fderiv ℝ b x (u x)) := by
    rw [((ha.differentiable (by simp) x).hasFDerivAt.inner ℝ
      (hb.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,add_comm]
  have hI : Integrable (fun x => fderiv ℝ (fun y => inner ℝ (a y) (b y)) x (u x)) volume :=
    (hleft.add hright).congr (Eventually.of_forall fun x => (he x).symm)
  have hz := integral_eq_zero (ha.inner ℝ hb) hu hFlux hI hdiv
  simp_rw [he] at hz
  rw [integral_add hleft hright] at hz
  linarith

end EulerLean.Euler.GlobalTransportCancellation
