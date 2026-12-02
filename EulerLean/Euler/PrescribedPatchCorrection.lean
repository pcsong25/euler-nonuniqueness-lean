import EulerLean.Euler.PrescribedPatchL2Path
import EulerLean.Euler.CompactStreamVorticityPath
import EulerLean.Euler.CanonicalDivWeakCurl
import EulerLean.Euler.RelativeConservativeCurl
import EulerLean.Euler.SpacetimeVorticityL2
import EulerLean.Imported.LeanPDE.JointRepresentative
import Mathlib.MeasureTheory.Function.Holder

/-!
# One actual joint positive cutoff-curl correction for the transported patches

Source PDF p.86, the normalized +(2*pi)^(-1)K*div(curl(V)*w) correction.
For a genuine compact spacetime stream P, its actual physical spatial curl
is 2*pi times the already proved Delta_x P/(2*pi) family. That smooth compact
family has true CONTINUOUS L-infinity classes. Primary Holder bilinearity
with the actual strong L2 relative velocity therefore gives continuous L2
classes of curl(V)*w. The actual bounded correction CLM preserves continuity.

The pinned, audited joint-representative theorem chooses ONE globally
strongly measurable representative with EVERY closed-time section agreement.
Actual compact-time class bounds and RAW product Tonelli give genuine
spacetime L2 membership before any norm conversion. Both compact spatial
derivative tests are absolutely integrable by real L2 Holder. No arbitrary
Lp coercion is assumed jointly measurable.

The final theorem takes actual two RLFs/exact transports from SAME compact
bounded L1 data and the actual compact stream. It DERIVES the global relative
L2 path, then chooses the correction ONCE BEFORE ALL test functions. No
relative L2, source carrier, circulation, coefficient continuity, correction
regularity or tested-integrability oracle is a final input. Individual self
velocities need not be globally L2; the cutoff exterior need not be curl free.
This supplies the true time-integrability prerequisites, not the projected
relative momentum equation, energy law or uniqueness conclusion.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchCorrection
open Set Filter MeasureTheory CanonicalDivL2
open scoped ENNReal Topology
abbrev Time := Icc (0 : ℝ) 1

/-- This is the actual derivative-defined curl by physicalCurl_eq below. -/
def physicalCurl (P : ℝ × Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  (2 * Real.pi) * CompactStreamVorticityPath.vorticity P t x

/-- The physical factor is proved from the actual smooth stream derivatives. -/
theorem physicalCurl_eq {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) (t : ℝ) (x : Plane) :
    physicalCurl P t x = exteriorCurl (fun y => StreamTestDerivatives.streamTest P (t,y)) x :=
  (RelativeConservativeCurl.curl_exterior (CompactStreamVorticityPath.smooth_slice hP t)
    (CompactStreamVorticityPath.compact_slice hcP t) x).symm

theorem curl_memLp {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) (t : ℝ) : MemLp (physicalCurl P t) ⊤ volume :=
  (CompactStreamVorticityPath.memLp_at hP hcP t ⊤).const_mul (2 * Real.pi)

def curlClass {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) (t : Time) : Lp ℝ ⊤ (volume : Measure Plane) :=
  (curl_memLp hP hcP t).toLp (physicalCurl P t)

/-- Genuine L-infinity continuity comes from the compact smooth scalar, not a generic rough path. -/
theorem continuous_curlClass {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) : Continuous (curlClass hP hcP) := by
  have hh := (CompactStreamVorticityPath.continuous_toLp_on hP hcP (p := ⊤) le_top 1).const_smul (2 * Real.pi)
  convert hh using 1
  funext t
  exact MemLp.toLp_const_smul (2 * Real.pi) (CompactStreamVorticityPath.memLp_at hP hcP t ⊤)

def weightedClass {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) {w : ℝ → Plane → Plane}
    (hw : StrongLpPath w 2 (by norm_num) volume) (t : Time) : VectorL2 :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ⊤ 2 2 (curlClass hP hcP t)
    ((hw.memLp t t.2).toLp (w t))

theorem continuous_weightedClass {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) {w : ℝ → Plane → Plane}
    (hw : StrongLpPath w 2 (by norm_num) volume) : Continuous (weightedClass hP hcP hw) :=
  (((ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ⊤ 2 2).continuous.comp
    (continuous_curlClass hP hcP)).clm_apply hw.continuous

/-- Primary Holder representatives agree only spatially a.e.; that scope is kept explicit. -/
theorem weightedClass_ae {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) {w : ℝ → Plane → Plane}
    (hw : StrongLpPath w 2 (by norm_num) volume) (t : Time) :
    (weightedClass hP hcP hw t : Plane → Plane) =ᵐ[volume]
      fun x => physicalCurl P t x • w t x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
      (curlClass hP hcP t) ((hw.memLp t t.2).toLp (w t)),
    (curl_memLp hP hcP t).coeFn_toLp,(hw.memLp t t.2).coeFn_toLp] with x hB hζ hwx
  calc
    _ = (curlClass hP hcP t x) • (((hw.memLp t t.2).toLp (w t)) x) := hB
    _ = _ := by
      change (((curl_memLp hP hcP t).toLp (physicalCurl P t)) x) •
        (((hw.memLp t t.2).toLp (w t)) x) = _
      rw [hζ,hwx]

theorem correctionClass_eq {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) {w : ℝ → Plane → Plane}
    (hw : StrongLpPath w 2 (by norm_num) volume) (t : Time) :
    correction (weightedClass hP hcP hw t) =
      weightedCorrection (curl_memLp hP hcP t) (hw.memLp t t.2) := by
  congr 1
  apply Lp.ext
  exact (weightedClass_ae hP hcP hw t).trans
    (((hw.memLp t t.2).smul (curl_memLp hP hcP t)).coeFn_toLp).symm


/-- Actual continuous L2 classes are selected jointly with EVERY-time section agreement. -/
theorem exists_joint_correction {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) {w : ℝ → Plane → Plane}
    (hw : StrongLpPath w 2 (by norm_num) volume) :
    ∃ C : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry C) ∧
      StrongLpPath C 2 (by norm_num) volume ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) 1), C t =ᵐ[volume]
        (weightedCorrection (curl_memLp hP hcP t) (hw.memLp t ht) : Plane → Plane)) ∧
      MemLp (Function.uncurry C) 2 WeakEquation.spacetimeVolume := by
  let z : Time → VectorL2 := fun t => correction (weightedClass hP hcP hw t)
  have hz : Continuous z := correction.continuous.comp (continuous_weightedClass hP hcP hw)
  obtain ⟨U,hU,hsection⟩ := hz.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
  let C (t : ℝ) (x : Plane) : Plane := U (projIcc 0 1 zero_le_one t,x)
  have hC : StronglyMeasurable (Function.uncurry C) :=
    hU.comp_measurable (((continuous_projIcc (h := zero_le_one)).measurable.comp measurable_fst).prodMk measurable_snd)
  have hCe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : C t =ᵐ[volume] (z ⟨t,ht⟩ : Plane → Plane) := by
    simpa only [C,projIcc_of_mem zero_le_one ht] using hsection ⟨t,ht⟩
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (C t) 2 volume :=
    (Lp.memLp (z ⟨t,ht⟩)).ae_eq (hCe t ht).symm
  have hEq (t : Time) : (hm t t.2).toLp (C t) = z t :=
    Lp.ext ((hm t t.2).coeFn_toLp.trans (hCe t t.2))
  have hpath : StrongLpPath C 2 (by norm_num) volume :=
    ⟨hm,hz.congr (fun t => (hEq t).symm)⟩
  refine ⟨C,hC,hpath,?_,?_⟩
  · intro t ht
    simpa only [z,correctionClass_eq] using hCe t ht
  · obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hz.continuousOn
    have hK0 : 0 ≤ K := (norm_nonneg (z ⟨0,⟨le_rfl,zero_le_one⟩⟩)).trans
      (hK ⟨0,⟨le_rfl,zero_le_one⟩⟩ (mem_univ _))
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
    apply (SpacetimeVorticityL2.memLp_prod_two_and_norm_le hC.aestronglyMeasurable
      (by simp : ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) univ ≤ 1) hK0 ?_).1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨hm t ht',?_⟩
    change (eLpNorm (C t) 2 volume).toReal ≤ K
    rw [eLpNorm_congr_ae (hCe t ht')]
    simpa only [← Lp.norm_def] using hK ⟨t,ht'⟩ (mem_univ _)


/-- Genuine product L2 membership precedes both full-spacetime compact tested integrals. -/
theorem tested_integrable {C : ℝ → Plane → Plane}
    (hC : MemLp (Function.uncurry C) 2 WeakEquation.spacetimeVolume)
    {ψ : ℝ × Plane → ℝ} (hψ : WeakEquation.IsInteriorTest ψ) :
    Integrable (fun z => fderiv ℝ ψ z (0,C z.1 z.2)) WeakEquation.spacetimeVolume ∧
      Integrable (fun z => fderiv ℝ ψ z (0,perp (C z.1 z.2))) WeakEquation.spacetimeVolume := by
  let A : ℝ × Plane → Plane →L[ℝ] ℝ := fun z =>
    StreamTestDerivatives.spatialPart (fderiv ℝ ψ z)
  have hAc : HasCompactSupport A := (hψ.compactSupport.fderiv ℝ).comp_left (map_zero _)
  have hAm : Continuous A := StreamTestDerivatives.spatialPart.continuous.comp
    (hψ.smooth.continuous_fderiv (by simp))
  have hA2 : MemLp A 2 WeakEquation.spacetimeVolume :=
    (hAm.memLp_of_hasCompactSupport hAc).restrict WeakEquation.spacetimeSlab
  have hrot : MemLp (fun z : ℝ × Plane => perp (C z.1 z.2)) 2 WeakEquation.spacetimeVolume :=
    (ContinuousLinearMap.mul ℝ Plane Complex.I).comp_memLp' hC
  constructor
  · have hh := (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin 1 hA2 hC
    exact memLp_one_iff_integrable.mp hh
  · have hh := (ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin 1 hA2 hrot
    exact memLp_one_iff_integrable.mp hh

/-- The SAME actual transported patches discharge all relative-path inputs before choosing ONE correction. -/
theorem exists_for_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow
      (PrescribedPatchWeakTransport.drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow
      (PrescribedPatchWeakTransport.drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁)
    (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    ∃ (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x - canonicalVelocity (ω₂ t) x)
        2 (by norm_num) volume) (C : ℝ → Plane → Plane),
      StronglyMeasurable (Function.uncurry C) ∧ StrongLpPath C 2 (by norm_num) volume ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) 1), C t =ᵐ[volume]
        (weightedCorrection (curl_memLp hP hcP t) (hw.memLp t ht) : Plane → Plane)) ∧
      MemLp (Function.uncurry C) 2 WeakEquation.spacetimeVolume ∧
      ∀ ψ : ℝ × Plane → ℝ, WeakEquation.IsInteriorTest ψ →
        Integrable (fun z => fderiv ℝ ψ z (0,C z.1 z.2)) WeakEquation.spacetimeVolume ∧
          Integrable (fun z => fderiv ℝ ψ z (0,perp (C z.1 z.2))) WeakEquation.spacetimeVolume := by
  have hV := StreamTestDerivatives.contDiff_streamTest hP
  have hcV : HasCompactSupport (StreamTestDerivatives.streamTest P) :=
    hcP.of_isClosed_subset (isClosed_tsupport _)
      (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  have hw := (PrescribedPatchL2Path.relative_strongLp_two hflow₁ hflow₂
    htransport₁ htransport₂ h1 hTop hc hV hcV).1
  obtain ⟨C,hCm,hCp,hCe,hC2⟩ := exists_joint_correction hP hcP hw
  exact ⟨hw,C,hCm,hCp,hCe,hC2,fun ψ hψ => tested_integrable hC2 hψ⟩

end EulerLean.Euler.PrescribedPatchCorrection
