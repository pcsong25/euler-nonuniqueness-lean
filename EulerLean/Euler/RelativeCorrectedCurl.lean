import EulerLean.Euler.RelativeConservativeCurl
import EulerLean.Euler.CanonicalDivWeakCurl
import EulerLean.Euler.RelativePatchCorrectionEnergy
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Actual cutoff-curl cancellation in the relative spatial stream test

Source PDF p.86. The actual conservative relative convection has flux
2*pi times the normalized relative vorticity flux PLUS curl(V)*w. The
actual positive normalized CanonicalDivL2 correction has weak physical
curl div(curl(V)*w). The two already proved integral identities therefore
cancel that exterior-curl contribution, with all tested integrabilities
proved before combining the integrals.

The exterior is the genuine compact stream J grad P. The final theorem
DERIVES global L2 membership of the relative self velocity from the true
equal circulations and compact carriers of the two bounded L1 sources.
Neither individual self velocity is required to belong to global L2.
No global curl-zero condition is imposed on V. The correction is the
actual normalized bounded L2 operator, calibrated on genuine smooth
sources as +(2*pi)^(-1) K*div; no rough pointwise kernel formula is assumed.

This module proves a fixed-time corrected spatial curl identity. The
relative time equation, nonconservative weak-Jacobian/energy testing and
Osgood uniqueness still require their actual proofs. No projected PDE,
energy differential inequality or analytic-patch identification is input.
-/

noncomputable section
namespace EulerLean.Euler.RelativeCorrectedCurl
open Set Filter MeasureTheory RelativeConservativeCurl CanonicalDivL2
open scoped ENNReal Topology

/-- Literal normalized vorticity difference flux for the SAME exterior. -/
def transportFlux (ω₁ ω₂ : Plane → ℝ) (V : Plane → Plane) (x : Plane) : Plane :=
  (ω₁ x - ω₂ x) • (canonicalVelocity ω₁ x + V x) +
    ω₂ x • (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x)

/-- Actual physical exterior curl, with its positive source sign. -/
theorem relativeFlux_split (ω₁ ω₂ ψ : Plane → ℝ) (V : Plane → Plane) (x : Plane) :
    fderiv ℝ ψ x (relativeFlux ω₁ ω₂ V x) =
      (2 * Real.pi) * fderiv ℝ ψ x (transportFlux ω₁ ω₂ V x) +
        exteriorCurl V x * fderiv ℝ ψ x (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) := by
  simp only [relativeFlux, transportFlux, exteriorCurl, map_add, map_smul, smul_eq_mul]

/-- The actual positive correction cancels the exterior curl in the conservative stream test. -/
theorem corrected_test {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    {P ψ : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hw : MemLp (fun x => canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) 2 volume) :
    let hζ := memLp_top_exteriorCurl (ConvectionIntegration.contDiff_streamTest hP)
      (ConvectionIntegration.hasCompactSupport_streamTest hcP)
    let C := weightedCorrection hζ hw
    Integrable (relativeTensorTest ω₁ ω₂ (exterior P) ψ) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x)) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (perp (C x))) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (C x)) volume ∧
      (∫ x, fderiv ℝ ψ x (C x)) = 0 ∧
      (∫ x, relativeTensorTest ω₁ ω₂ (exterior P) ψ x) -
        (∫ x, fderiv ℝ ψ x (perp (C x))) =
        -(2 * Real.pi) * ∫ x, fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x) := by
  let hζ := memLp_top_exteriorCurl (ConvectionIntegration.contDiff_streamTest hP)
    (ConvectionIntegration.hasCompactSupport_streamTest hcP)
  let C := weightedCorrection hζ hw
  have hA := relative_convection_test h₁1 h₁T h₂1 h₂T hP hcP hψ hcψ
  have hB := CanonicalDivWeakCurl.weighted_weak_div_curl hζ hw hψ hcψ
  have hScaled : Integrable (fun x => (2 * Real.pi) *
      fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x)) volume := by
    apply (hA.2.1.sub hB.2.2.1).congr
    filter_upwards [] with x
    change fderiv ℝ ψ x (relativeFlux ω₁ ω₂ (exterior P) x) -
      exteriorCurl (exterior P) x * fderiv ℝ ψ x (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) = _
    rw [relativeFlux_split]
    ring
  have hπ : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hS : Integrable (fun x => fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x)) volume :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hπ) _).mp hScaled
  refine ⟨hA.1,hS,hB.2.1,hB.1,hB.2.2.2.1,?_⟩
  have hInt : (∫ x, fderiv ℝ ψ x (relativeFlux ω₁ ω₂ (exterior P) x)) =
      (2 * Real.pi) * (∫ x, fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x)) +
        ∫ x, exteriorCurl (exterior P) x * fderiv ℝ ψ x (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) := by
    calc
      _ = ∫ x, (2 * Real.pi) * fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x) +
          exteriorCurl (exterior P) x * fderiv ℝ ψ x (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) :=
        integral_congr_ae (Eventually.of_forall (relativeFlux_split ω₁ ω₂ ψ (exterior P)))
      _ = _ := by rw [integral_add hScaled hB.2.2.1, integral_const_mul]
  rw [hA.2.2,hB.2.2.2.2,hInt]
  ring


/-- Equal circulation supplies the genuine L2 difference guard before any correction is used. -/
theorem equal_circulation_corrected_test {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hmass : (∫ x, ω₁ x) = ∫ x, ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₁ x = 0)
    (hs₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω₂ x = 0)
    {P ψ : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    ∃ hw : MemLp (fun x => canonicalVelocity ω₁ x - canonicalVelocity ω₂ x) 2 volume,
      let hζ := memLp_top_exteriorCurl (ConvectionIntegration.contDiff_streamTest hP)
        (ConvectionIntegration.hasCompactSupport_streamTest hcP)
      let C := weightedCorrection hζ hw
      Integrable (relativeTensorTest ω₁ ω₂ (exterior P) ψ) volume ∧
        Integrable (fun x => fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x)) volume ∧
        Integrable (fun x => fderiv ℝ ψ x (perp (C x))) volume ∧
        Integrable (fun x => fderiv ℝ ψ x (C x)) volume ∧
        (∫ x, fderiv ℝ ψ x (C x)) = 0 ∧
        (∫ x, relativeTensorTest ω₁ ω₂ (exterior P) ψ x) -
          (∫ x, fderiv ℝ ψ x (perp (C x))) =
          -(2 * Real.pi) * ∫ x, fderiv ℝ ψ x (transportFlux ω₁ ω₂ (exterior P) x) := by
  have h₁3 : MemLp ω₁ (ENNReal.ofReal 3) volume :=
    Flow.RegularFlowStrongTransport.memLp_of_one_top h₁1 h₁T (by norm_num : (1 : ℝ) ≤ 3)
  have h₂3 : MemLp ω₂ (ENNReal.ofReal 3) volume :=
    Flow.RegularFlowStrongTransport.memLp_of_one_top h₂1 h₂T (by norm_num : (1 : ℝ) ≤ 3)
  have hw := RelativePatchCorrectionEnergy.memLp_velocity_difference
    (by norm_num : (2 : ℝ) < 3) h₁1 h₁3 h₂1 h₂3 hmass hs₁ hs₂
  exact ⟨hw, corrected_test h₁1 h₁T h₂1 h₂T hP hcP hψ hcψ hw⟩

end EulerLean.Euler.RelativeCorrectedCurl
