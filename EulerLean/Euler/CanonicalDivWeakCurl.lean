import EulerLean.Euler.CanonicalDivL2
import EulerLean.Euler.CanonicalCurl
import EulerLean.Euler.ConvectionIntegration
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Genuine weak divergence and curl of the normalized L2 K-div extension

Source PDF86-87. The concrete CanonicalDivL2.correction is the POSITIVE
(2*pi)^(-1) K*div operator on smooth compact sources, calibrated with the
origin-including physical curl of K. For each actual compact smooth scalar
test, its real spatial covector is in L2. Primary Holder lpPairing constructs
a genuine continuous tested functional and proves actual tested integrability.

Smooth compact sources obey zero weak divergence and weak curl equal to
div(F), using the literal calibrated convolution, actual kernel curl/divergence
and genuine compact-factor integration by parts. Primary GENERIC vector-valued
smooth compact density in L2 and closedness of the continuous tested identities
then prove BOTH identities for EVERY actual L2 source class. No new density
or sequence oracle, rough pointwise kernel integral, desired curl identity,
L1 source hypothesis or global individual self-velocity L2 is supplied.

For F=zeta*w, actual L-infinity and L2 membership give the true product L2
before the final weighted correction theorem. Its tested sign is
integral Dpsi[J correction(F)] = -integral zeta*Dpsi[w], precisely physical
curl(correction(F))=div(F); no extra 2*pi remains. This does not prove the
projected relative evolution, transport energy cancellation or patch uniqueness.
No private proof is ported; primary Lp.dense_hasCompactSupport_contDiff suffices.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalDivWeakCurl
open Set Filter MeasureTheory CanonicalDivL2 ContinuousLinearMap
open scoped ENNReal Topology

def testPair (A : Plane → Plane →L[ℝ] ℝ) (hA : MemLp A 2 volume) : VectorL2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).lpPairing volume 2 2 (hA.toLp A)

theorem testPair_integrable (A : Plane → Plane →L[ℝ] ℝ) (hA : MemLp A 2 volume) (F : VectorL2) :
    Integrable (fun x => A x (F x)) volume :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin 1 hA (Lp.memLp F))

theorem testPair_eq_integral (A : Plane → Plane →L[ℝ] ℝ) (hA : MemLp A 2 volume) (F : VectorL2) :
    testPair A hA F = ∫ x, A x (F x) := by
  rw [testPair, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hA.coeFn_toLp] with x hx
  rw [hx]
  rfl

def rotate : VectorL2 →L[ℝ] VectorL2 :=
  ((ContinuousLinearMap.mul ℝ Plane) Complex.I).compLpL 2 volume

theorem rotate_ae (F : VectorL2) : (rotate F : Plane → Plane) =ᵐ[volume] fun x => perp (F x) :=
  ((ContinuousLinearMap.mul ℝ Plane) Complex.I).coeFn_compLpL F

theorem smooth_test_identities {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hcF : HasCompactSupport F) {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) :
    (∫ x, fderiv ℝ ψ x (smoothField F x)) = 0 ∧
      (∫ x, fderiv ℝ ψ x (perp (smoothField F x))) = -(∫ x, fderiv ℝ ψ x (F x)) := by
  let δ := CanonicalDivL2.divergence F
  have hδs := contDiff_divergence hF
  have hδc := hasCompactSupport_divergence hcF
  have hδ1 : MemLp δ 1 volume := hδs.continuous.memLp_of_hasCompactSupport hδc
  have hcanon : ∀ᵐ x ∂volume, Integrable (fun y => δ y • kernel (x - y)) volume ∧
      canonicalVelocity δ x = ∫ y, δ y • kernel (x - y) :=
    Eventually.of_forall fun x => ⟨RegularizedKernel.integrable_integrand hδs hδc x, rfl⟩
  have hd := canonical_spatial_distributionally_divergenceFree hδ1 hcanon hψ hcψ
  have hc := canonical_spatial_distributional_curl hδ1 hcanon hψ hcψ
  constructor
  · simp_rw [smoothField, map_smul, smul_eq_mul]
    rw [integral_const_mul, hd.2, mul_zero]
  · have he : (∫ x, fderiv ℝ ψ x (perp (smoothField F x))) = ∫ x, δ x * ψ x := by
      simp_rw [smoothField, perp_real_smul, map_smul, smul_eq_mul]
      rw [integral_const_mul, hc.2.2]
      field_simp
    rw [he]
    have hi := ConvectionIntegration.integral_fderiv_apply_compact (hψ.of_le (by simp)) (hF.of_le (by simp)) hcF
    have hdδ : (fun x => δ x * ψ x) = fun x => ψ x * LinearMap.trace ℝ Plane (fderiv ℝ F x).toLinearMap := by
      funext x
      simp only [δ, CanonicalDivL2.divergence, PlanarDivCurl.divergenceMap_apply, mul_comm]
    rw [hdδ]
    linarith


theorem class_test_identities (F : VectorL2) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hD : MemLp (fderiv ℝ ψ) 2 volume) :
    testPair (fderiv ℝ ψ) hD (correction F) = 0 ∧
      testPair (fderiv ℝ ψ) hD (rotate (correction F)) = -testPair (fderiv ℝ ψ) hD F := by
  let S : Set VectorL2 := {G | ∃ g : Plane → Plane, (G : Plane → Plane) =ᵐ[volume] g ∧
    HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g}
  have hdense : Dense S := Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hclosed : IsClosed {G : VectorL2 |
      testPair (fderiv ℝ ψ) hD (correction G) = 0 ∧
      testPair (fderiv ℝ ψ) hD (rotate (correction G)) = -testPair (fderiv ℝ ψ) hD G} :=
    (isClosed_eq ((testPair (fderiv ℝ ψ) hD).continuous.comp correction.continuous) continuous_const).inter
      (isClosed_eq ((testPair (fderiv ℝ ψ) hD).continuous.comp (rotate.continuous.comp correction.continuous))
        (testPair (fderiv ℝ ψ) hD).continuous.neg)
  apply closure_minimal (t := {G : VectorL2 |
      testPair (fderiv ℝ ψ) hD (correction G) = 0 ∧
      testPair (fderiv ℝ ψ) hD (rotate (correction G)) = -testPair (fderiv ℝ ψ) hD G}) ?_ hclosed (hdense F)
  intro G hG
  obtain ⟨g, he, hgc, hgs⟩ := hG
  let hg2 : MemLp g 2 volume := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hGclass : G = hg2.toLp g := Lp.ext (he.trans hg2.coeFn_toLp.symm)
  have hcal : (correction G : Plane → Plane) =ᵐ[volume] smoothField g := by
    rw [hGclass]
    exact applyFunction_smooth_ae hgs hgc
  have heD : testPair (fderiv ℝ ψ) hD (correction G) = ∫ x, fderiv ℝ ψ x (smoothField g x) := by
    rw [testPair_eq_integral]
    apply integral_congr_ae
    filter_upwards [hcal] with x hx
    rw [hx]
  have heC : testPair (fderiv ℝ ψ) hD (rotate (correction G)) = ∫ x, fderiv ℝ ψ x (perp (smoothField g x)) := by
    rw [testPair_eq_integral]
    apply integral_congr_ae
    filter_upwards [rotate_ae (correction G), hcal] with x hx hy
    rw [hx, hy]
  have heF : testPair (fderiv ℝ ψ) hD G = ∫ x, fderiv ℝ ψ x (g x) := by
    rw [testPair_eq_integral]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  change testPair (fderiv ℝ ψ) hD (correction G) = 0 ∧
    testPair (fderiv ℝ ψ) hD (rotate (correction G)) = -testPair (fderiv ℝ ψ) hD G
  rw [heD, heC, heF]
  exact smooth_test_identities hgs hgc hψ hcψ


theorem weak_div_curl {F : Plane → Plane} (hF : MemLp F 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => fderiv ℝ ψ x (applyFunction hF x)) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (perp (applyFunction hF x))) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (F x)) volume ∧
      (∫ x, fderiv ℝ ψ x (applyFunction hF x)) = 0 ∧
      (∫ x, fderiv ℝ ψ x (perp (applyFunction hF x))) = -(∫ x, fderiv ℝ ψ x (F x)) := by
  let hD : MemLp (fderiv ℝ ψ) 2 volume :=
    (hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hcψ.fderiv ℝ)
  let G := hF.toLp F
  let C := correction G
  have hrot : (fun x => fderiv ℝ ψ x (rotate C x)) =ᵐ[volume]
      (fun x => fderiv ℝ ψ x (perp (C x))) := by
    filter_upwards [rotate_ae C] with x hx
    rw [hx]
  have hrep : (fun x => fderiv ℝ ψ x (G x)) =ᵐ[volume] (fun x => fderiv ℝ ψ x (F x)) := by
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  have hi := class_test_identities G hψ hcψ hD
  refine ⟨testPair_integrable _ hD C,
    (testPair_integrable _ hD (rotate C)).congr hrot,
    (testPair_integrable _ hD G).congr hrep, ?_, ?_⟩
  · exact (testPair_eq_integral _ hD C).symm.trans hi.1
  · calc
      _ = testPair (fderiv ℝ ψ) hD (rotate C) := (integral_congr_ae hrot).symm.trans (testPair_eq_integral _ hD (rotate C)).symm
      _ = -testPair (fderiv ℝ ψ) hD G := hi.2
      _ = _ := by rw [testPair_eq_integral, integral_congr_ae hrep]


theorem weighted_weak_div_curl {ζ : Plane → ℝ} {w : Plane → Plane}
    (hζ : MemLp ζ ⊤ volume) (hw : MemLp w 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => fderiv ℝ ψ x (weightedCorrection hζ hw x)) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (perp (weightedCorrection hζ hw x))) volume ∧
      Integrable (fun x => ζ x * fderiv ℝ ψ x (w x)) volume ∧
      (∫ x, fderiv ℝ ψ x (weightedCorrection hζ hw x)) = 0 ∧
      (∫ x, fderiv ℝ ψ x (perp (weightedCorrection hζ hw x))) =
        -(∫ x, ζ x * fderiv ℝ ψ x (w x)) := by
  simpa only [weightedCorrection, Pi.smul_apply', map_smul, smul_eq_mul] using weak_div_curl (hw.smul hζ) hψ hcψ

end EulerLean.Euler.CanonicalDivWeakCurl
