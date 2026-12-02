import EulerLean.Euler.CanonicalDivergence
import EulerLean.Euler.CanonicalBounds
import EulerLean.Euler.FlowSupport

/-! Original raw weak-class speed and spatial-divergence packet.
Only genuine AE individual L1/Lq slice bounds and the SAME velocity's canonical
identity are used. The finite positive time measure derives M>=0. Individual
bounds pay the honest SUM<=2M. No flow, norm transport or strong time path is
assumed, and the entire spatial-test packet follows on ONE good time set. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.RawCanonicalDriftBounds
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem speed_and_divergence
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    {u : ℝ → Plane → Plane} {q M : ℝ}
    (hq : 3 ≤ q)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hslices : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      (MemLp (fun x => w (t,x)) 1 volume ∧
        (eLpNorm (fun x => w (t,x)) 1 volume).toReal ≤ M) ∧
      (MemLp (fun x => w (t,x)) (ENNReal.ofReal q) volume ∧
        (eLpNorm (fun x => w (t,x)) (ENNReal.ofReal q) volume).toReal ≤ M))
    (hcanonical : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      u t =ᵐ[volume] canonicalVelocity (fun x => w (t,x))) :
    0 ≤ M ∧
      (∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
        ‖u z.1 z.2‖ ≤ 2 * canonicalVelocityBoundConstant q * M) ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
        ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          Integrable (fun z : Plane => fderiv ℝ ψ z (u t z)) volume ∧
            (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0 := by
  have hq2 : 2 < q := by linarith
  have : NeBot (ae ((volume : Measure ℝ).restrict (Icc 0 1))) :=
    ae_restrict_neBot.mpr (by simp)
  obtain ⟨t₀, ht₀⟩ := hslices.exists
  refine ⟨ENNReal.toReal_nonneg.trans ht₀.1.2, ?_, ?_⟩
  · apply (Measure.ae_prod_iff_ae_ae
      (hum.measurable.norm measurableSet_Iic)).mpr
    filter_upwards [hslices, hcanonical] with t ht hc
    filter_upwards [hc] with x hx
    change ‖u t x‖ ≤ 2 * canonicalVelocityBoundConstant q * M
    rw [hx]
    calc
      _ ≤ (kernelConjugateConstant q + 1) * (2 * M) :=
        norm_canonicalVelocity_le_of_norms_le hq2 ht.1.1 ht.2.1 (by linarith [ht.1.2, ht.2.2]) x
      _ = 2 * canonicalVelocityBoundConstant q * M := by
        unfold canonicalVelocityBoundConstant
        ring
  · filter_upwards [hslices, hcanonical] with t ht hc
    have hfull : ∀ᵐ x ∂volume,
        Integrable (fun y : Plane => w (t,y) • kernel (x-y)) volume ∧
          u t x = ∫ y : Plane, w (t,y) • kernel (x-y) := by
      filter_upwards [hc] with x hx
      exact ⟨integrable_vorticity_smul_kernel_of_two_lt hq2 ht.1.1 ht.2.1 x, hx⟩
    intro ψ hψ hsupport
    exact canonical_spatial_distributionally_divergenceFree ht.1.1 hfull hψ hsupport

end EulerLean.Euler.RawCanonicalDriftBounds
