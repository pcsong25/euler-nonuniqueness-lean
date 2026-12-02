import EulerLean.Patch.CenteredCarrierLimit
import EulerLean.Euler.Transport

/-!
# Endpoint carrier closure for an actual transported density

The original regular flow and exact transport derive actual strong L1
classes. Physical times converging to tau therefore give genuine raw L1
convergence to the SAME actual density at tau. Current memberships and mass
are derived from the actual MP inverse before applying the closed-carrier
limit theorem. It derives centroid convergence and preserves the exact R.

No original speed, density/centroid/AE pointwise convergence, current first
moment, joint representative measurability or center continuity is assumed.
Time sequences need not be increasing or strict, and tau may be an endpoint.
This is an actual compactness ingredient, not a full concentration theorem.
-/

noncomputable section
namespace EulerLean.Patch.TransportedCarrierLimit

open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem integral_norm_sub_tendsto_zero {T τ : ℝ} {ts : ℕ → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hτ : τ ∈ Icc (0 : ℝ) T)
    (hts : ∀ n, ts n ∈ Icc (0 : ℝ) T) (hlim : Tendsto ts atTop (𝓝 τ)) :
    Tendsto (fun n => ∫ x : Plane, ‖μ (ts n) x - μ τ x‖) atTop (𝓝 0) := by
  have m1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport h1 t ht).1
  let σ : ℕ → Icc (0 : ℝ) T := fun n => ⟨ts n, hts n⟩
  let τ' : Icc (0 : ℝ) T := ⟨τ, hτ⟩
  have hσ : Tendsto σ atTop (𝓝 τ') := tendsto_subtype_rng.mpr hlim
  have hclass := ((Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htransport h1).tendsto τ').comp hσ
  have heq (n : ℕ) : ‖(m1 (ts n) (hts n)).toLp (μ (ts n)) - (m1 τ hτ).toLp (μ τ)‖ =
      ∫ x : Plane, ‖μ (ts n) x - μ τ x‖ := by
    rw [← MemLp.toLp_sub]
    simpa only [Integrable.toL1, Pi.sub_apply] using L1.norm_of_fun_eq_integral_norm
      (memLp_one_iff_integrable.mp ((m1 (ts n) (hts n)).sub (m1 τ hτ)))
  have h := (hclass.sub_const ((m1 τ hτ).toLp (μ τ))).norm
  simpa only [Function.comp_def, σ, τ', Pi.sub_apply, heq, sub_self, norm_zero] using h

/-- Actual transported endpoint closure, with all class, mass and raw-L1
limit certificates discharged from the SAME original RLF and initial data. -/
theorem centroid_and_carrier {T R τ : ℝ} {ts : ℕ → ℝ} (hR : 0 ≤ R)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hmass : (∫ x : Plane, μ₀ x) = 1)
    (hτ : τ ∈ Icc (0 : ℝ) T) (hts : ∀ n, ts n ∈ Icc (0 : ℝ) T)
    (hlim : Tendsto ts atTop (𝓝 τ))
    (hs : ∀ n, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ (ts n) y • y) R → μ (ts n) x = 0) :
    Integrable (fun x : Plane => μ τ x • x) volume ∧
      Tendsto (fun n => ∫ y : Plane, μ (ts n) y • y) atTop (𝓝 (∫ y : Plane, μ τ y • y)) ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (∫ y : Plane, μ τ y • y) R → μ τ x = 0) := by
  have m1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Integrable (μ t) volume :=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport h1 t ht).1
  have mTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : MemLp (μ t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport hTop t ht).1
  have hmassCurrent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (∫ x : Plane, μ t x) = 1 := by
    have hi := hflow.inverse_at t ht
    have hh := Transport.casimir_conserved_of_inverse (B := fun r : ℝ => r)
      hi.measurePreserving hi.inverse_measurePreserving hi.right_inverse_ae (htransport t ht)
      (memLp_one_iff_integrable.mp h1)
    exact hh.2.trans hmass
  exact CenteredCarrierLimit.centroid_and_carrier_of_l1_limit hR
    (fun n => m1 (ts n) (hts n)) (m1 τ hτ) (fun n => mTop (ts n) (hts n)) (mTop τ hτ)
    (fun n => hmassCurrent (ts n) (hts n)) (hmassCurrent τ hτ)
    (integral_norm_sub_tendsto_zero hflow htransport h1 hτ hts hlim) hs

end EulerLean.Patch.TransportedCarrierLimit
