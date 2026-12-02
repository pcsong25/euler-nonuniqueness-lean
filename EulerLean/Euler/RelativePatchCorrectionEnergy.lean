import EulerLean.Euler.CanonicalDivL2
import EulerLean.Euler.NeutralCanonicalL2
import EulerLean.Euler.CanonicalStability

/-!
# Actual finite relative kinetic energy and cutoff-curl correction work

Source PDF86-87, prescribed-exterior patch uniqueness. Equal circulation
cancels the far kernel value inside genuinely integrable canonical rows.
Thus two compact L1/Lq vorticities, q>2, have an ACTUAL L2 self-velocity
DIFFERENCE; neither individual self velocity is required to be L2.

The concrete normalized L2 correction constructed in CanonicalDivL2 is
POSITIVE (2*pi)^(-1) K*div on smooth compact sources and has the genuine
bounded L2 extension already proved there. Actual Holder/Cauchy--Schwarz
first proves absolute integrability of its pairing with the relative
velocity, then bounds the work by 8*||curl V||infty*||w||2^2. A compact
smooth exterior supplies its actual curl; no global curl-zero assertion
is made. The final same-circulation theorem derives the relative L2 guard
from the actual source data before applying this estimate.

This is a static operator-energy prerequisite, independent of contour
existence. Rough curl calibration, the projected relative PDE, transport
energy cancellation, self-gradient estimate and Osgood uniqueness remain
separate obligations. No desired energy law/uniqueness or relative L2
membership is supplied to the final theorem. No private proof is ported.
-/

noncomputable section
namespace EulerLean.Euler.RelativePatchCorrectionEnergy
open Set Filter MeasureTheory CanonicalDivL2
open scoped ENNReal Topology

theorem memLp_velocity_difference {q : ℝ} (hq : 2 < q) {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁q : MemLp ω₁ (ENNReal.ofReal q) volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂q : MemLp ω₂ (ENNReal.ofReal q) volume)
    (hmass : (∫ x, ω₁ x) = ∫ x, ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₁ x = 0)
    (hs₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₂ x = 0) :
    MemLp (fun x => canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) 2 volume := by
  have hz : (∫ x, ω₁ x - ω₂ x) = 0 := by
    rw [integral_sub (memLp_one_iff_integrable.mp h₁1) (memLp_one_iff_integrable.mp h₂1), hmass, sub_self]
  have hs : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₁ x - ω₂ x = 0 := by
    filter_upwards [hs₁, hs₂] with x hx hy hout
    rw [hx hout, hy hout, sub_self]
  have hm := NeutralCanonicalL2.memLp_two_canonicalVelocity hq (h₁1.sub h₂1) (h₁q.sub h₂q) hz hs
  exact hm.ae_eq (Eventually.of_forall fun x => canonicalVelocity_sub hq h₁1 h₁q h₂1 h₂q x)

theorem correction_work {ζ : Plane → ℝ} {w : Plane → Plane}
    (hζ : MemLp ζ ⊤ volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => inner ℝ (w x) (weightedCorrection hζ hw x)) volume ∧
      |∫ x, inner ℝ (w x) (weightedCorrection hζ hw x)| ≤
        8 * (eLpNorm ζ ⊤ volume).toReal * (eLpNorm w 2 volume).toReal ^ 2 := by
  let C := weightedCorrection hζ hw
  have he : (fun x => inner ℝ ((hw.toLp w) x) (C x)) =ᵐ[volume]
      (fun x => inner ℝ (w x) (C x)) := by
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx]
  have hI := (L2.integrable_inner (𝕜 := ℝ) (hw.toLp w) C).congr he
  refine ⟨hI, ?_⟩
  have hCn : ‖C‖ ≤ 8 * (eLpNorm ζ ⊤ volume).toReal * (eLpNorm w 2 volume).toReal := by
    rw [Lp.norm_def]
    exact (weighted_correction_bound hζ hw).2
  calc
    _ = |inner ℝ (hw.toLp w) C| := by rw [← integral_congr_ae he, ← L2.inner_def]
    _ ≤ ‖hw.toLp w‖ * ‖C‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖hw.toLp w‖ * (8 * (eLpNorm ζ ⊤ volume).toReal * (eLpNorm w 2 volume).toReal) :=
      mul_le_mul_of_nonneg_left hCn (norm_nonneg _)
    _ = _ := by rw [Lp.norm_toLp]; ring

theorem cutoff_exterior_work {V : Plane → Plane} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hc : HasCompactSupport V) {w : Plane → Plane} (hw : MemLp w 2 volume) :
    Integrable (fun x => inner ℝ (w x)
      (weightedCorrection (memLp_top_exteriorCurl hV hc) hw x)) volume ∧
      |∫ x, inner ℝ (w x) (weightedCorrection (memLp_top_exteriorCurl hV hc) hw x)| ≤
        8 * (eLpNorm (exteriorCurl V) ⊤ volume).toReal * (eLpNorm w 2 volume).toReal ^ 2 :=
  correction_work (memLp_top_exteriorCurl hV hc) hw


theorem equal_circulation_cutoff_work {q : ℝ} (hq : 2 < q) {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁q : MemLp ω₁ (ENNReal.ofReal q) volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂q : MemLp ω₂ (ENNReal.ofReal q) volume)
    (hmass : (∫ x, ω₁ x) = ∫ x, ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₁ x = 0)
    (hs₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₂ x = 0)
    {V : Plane → Plane} (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hc : HasCompactSupport V) :
    let w := fun x => canonicalVelocity ω₁ x - canonicalVelocity ω₂ x
    ∃ hw : MemLp w 2 volume,
      Integrable (fun x => inner ℝ (w x) (weightedCorrection (memLp_top_exteriorCurl hV hc) hw x)) volume ∧
        |∫ x, inner ℝ (w x) (weightedCorrection (memLp_top_exteriorCurl hV hc) hw x)| ≤
          8 * (eLpNorm (exteriorCurl V) ⊤ volume).toReal * (eLpNorm w 2 volume).toReal ^ 2 := by
  let hw := memLp_velocity_difference hq h₁1 h₁q h₂1 h₂q hmass hs₁ hs₂
  exact ⟨hw, cutoff_exterior_work hV hc hw⟩

end EulerLean.Euler.RelativePatchCorrectionEnergy
