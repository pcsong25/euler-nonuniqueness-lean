import EulerLean.Patch.ExteriorMaterialAnalytic
import EulerLean.Patch.SignedProbabilityMaterial
import EulerLean.Patch.ExteriorRealCauchyBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# All actual spatial orders of the frozen-direction material integral

Source PDF p.32, the material-integral ingredient of (4.5). The direction
v is FIXED in space. The actual original operator field R_v(x) is first
represented by its genuinely integrable reciprocal-cube integral, whose
holomorphy is derived by dominated differentiation. Its bound on the
receiving ball comes from the proved self antisymmetrization, BEFORE
Cauchy estimates and real scalar restriction bound all actual spatial
iterated Frechet derivatives.

The quantitative bound is n!/(d/4)^n times
16*B*TV/d^3+48*TV^2/d^4, with no density-height value or boundary self
speed. For a probability tag of signed strength Gamma*epsilon the true
variation is Gamma, proved before substitution. Thus the Gamma*B and
Gamma^2 contributions retain the physical scaling needed at every order.
No analytic field, all-order estimate or desired derivative is assumed.

These are SPATIAL derivatives of the actual integral. A temporal/material
PDE identity, a jet for an evolving observer, hierarchy summation, full
(4.5) and joint time C-infinity remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorMaterialAllDerivatives
open Set Filter MeasureTheory Euler ExteriorMaterialAnalytic Metric
open scoped Topology

theorem all_orders {ω : Plane → ℝ} {v : Plane} {u w : Plane → Plane} {d B : ℝ} {x : Plane}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hw : AEStronglyMeasurable w volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖v-w y‖ ≤ B)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → u y=canonicalVelocity ω y+w y) (n : ℕ) :
    Integrable (ExteriorMaterialRate.materialDensity ω x v u) volume ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (field ω v u) x ∧
      ‖iteratedFDeriv ℝ n (field ω v u) x‖ ≤
        (n.factorial : ℝ)*(16*B*(∫ y, ‖ω y‖)/d^3+48*(∫ y, ‖ω y‖)^2/d^4)/(d/4)^n := by
  have hh := holomorphic_representation h1 hTop hw hd hgap hrel hfield
  let F := coefficient ω v u
  have hself : x ∈ Metric.ball x (d/2) := Metric.mem_ball_self (half_pos hd)
  have hFc : ContDiffAt ℂ (⊤ : ℕ∞) F x := (hh.1 x hself).contDiffAt
  have hFR : ContDiffAt ℝ (⊤ : ℕ∞) F x := hFc.restrict_scalars ℝ
  have hFn : ContDiffAt ℂ (n : ℕ∞) F x :=
    hFc.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))
  have hNorm : ‖iteratedFDeriv ℝ n F x‖=‖iteratedDeriv n F x‖ := by
    calc
      _ = ‖iteratedFDeriv ℂ n F x‖ := by
        rw [←hFn.restrictScalars_iteratedFDeriv (𝕜 := ℝ),Function.comp_apply,
          ContinuousMultilinearMap.norm_restrictScalars]
      _ = _ := norm_iteratedFDeriv_eq_norm_iteratedDeriv
  have hBall : Metric.closedBall x (d/4) ⊆ Metric.ball x (d/2) := by
    intro z hz
    have hh := Metric.mem_closedBall.mp hz
    change dist z x < d/2
    linarith
  have hDiff : DiffContOnCl ℂ F (Metric.ball x (d/4)) :=
    (hh.1.differentiableOn.mono (closure_ball_subset_closedBall.trans hBall)).diffContOnCl
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : 0 < d/4) hDiff
    (fun z hz => (hh.2 z (hBall (Metric.sphere_subset_closedBall hz))).2.2)
  have hEq : field ω v u =ᶠ[𝓝 x] conjugateOperator ∘ F := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with z hz
    exact (hh.2 z hz).2.1
  have hSmooth : ContDiffAt ℝ (⊤ : ℕ∞) (field ω v u) x :=
    (conjugateOperator.contDiff.contDiffAt.comp x hFR).congr_of_eventuallyEq hEq
  have hL : ‖conjugateOperator‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [norm_conjugateOperator_apply,one_mul]
  have hBound := conjugateOperator.norm_iteratedFDeriv_comp_left hFR
    (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))
  refine ⟨(hh.2 x hself).1,hSmooth,?_⟩
  calc
    _ = ‖iteratedFDeriv ℝ n (conjugateOperator ∘ F) x‖ :=
      congrArg norm ((hEq.iteratedFDeriv ℝ n).eq_of_nhds)
    _ ≤ ‖conjugateOperator‖*‖iteratedFDeriv ℝ n F x‖ := hBound
    _ ≤ 1*‖iteratedFDeriv ℝ n F x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedDeriv n F x‖ := by rw [one_mul,hNorm]
    _ ≤ _ := hC

theorem signed_probability_all_orders {μ : Plane → ℝ} {v : Plane} {u w : Plane → Plane}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) (hmass : (∫ y : Plane, μ y)=1)
    {Γ ε d B : ℝ} (hΓ : 0 ≤ Γ) (hε : |ε|=1) (hw : AEStronglyMeasurable w volume)
    {x : Plane} (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → ‖v-w y‖ ≤ B)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 →
      u y=canonicalVelocity (fun z => (Γ*ε)*μ z) y+w y) (n : ℕ) :
    Integrable (ExteriorMaterialRate.materialDensity (fun y => (Γ*ε)*μ y) x v u) volume ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (field (fun y => (Γ*ε)*μ y) v u) x ∧
      ‖iteratedFDeriv ℝ n (field (fun y => (Γ*ε)*μ y) v u) x‖ ≤
        (n.factorial : ℝ)*(16*B*Γ/d^3+48*Γ^2/d^4)/(d/4)^n := by
  have hsgap : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 → d ≤ ‖x-y‖ :=
    hgap.mono (fun y hy hn => hy (right_ne_zero_of_mul hn))
  have hsrel : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 → ‖v-w y‖ ≤ B :=
    hrel.mono (fun y hy hn => hy (right_ne_zero_of_mul hn))
  have hh := all_orders (h1.const_mul (Γ*ε)) (hTop.const_mul (Γ*ε)) hw hd hsgap hsrel hfield n
  have hm := (SignedProbabilityMaterial.norm_mass (memLp_one_iff_integrable.mp h1) hpos hmass hΓ hε).2
  refine ⟨hh.1,hh.2.1,?_⟩
  simpa only [hm] using hh.2.2

end EulerLean.Patch.ExteriorMaterialAllDerivatives
