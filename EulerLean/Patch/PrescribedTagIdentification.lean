import EulerLean.Patch.PrescribedExteriorTagTransport
import EulerLean.Euler.IntervalPrescribedPatchUniqueness

/-!
# Identifying the original physical tag with an actual prescribed candidate

Source PDF86–87, the fixed-exterior identification step. The original
physical RLF and its tag need agree with the compact prescribed drift
ONLY where the current tag is positive. Initial nonnegativity and actual
MP inverse transport first give every-time nonnegativity. A genuine
measurable modification justifies reverse Fubini, deriving product-AE
nonnegativity before positivity is used to handle all active labels.

The proved localization adapter constructs an auxiliary RLF transporting
the SAME original unsigned and signed tags. Compare this with ANY actual
candidate RLF for canonical(epsilon*muA)+J grad_x Pe transporting the SAME
initial unsigned density. Signed transport and joint measurability are
derived by actual scalar multiplication. Certified fixed-exterior
nonlinear energy/CZ/Osgood uniqueness then gives scaled density equality
at EVERY physical closed time and everywhere canonical self-velocity
equality. For nonzero epsilon literal cancellation yields the original
unsigned tags' equality as well.

All current memberships, coarse supports, relative-energy integrability
and estimates come from the initial L1/top/compact datum and the actual
flows through the certified uniqueness theorem. No such certificate,
auxiliary transport, desired PDE or energy law is an input. The original
maps never acquire an unsupported global velocity congruence. The
compact exterior may have curl outside the physical patch tube.

Candidate flow and transport are honest generic actual-solution inputs;
the analytic contour construction must supply them. No analytic
candidate, uniform-in-radius deformation estimate, SAME-disk difference
bound, or complete Lemma3.4 is constructed or claimed here. Physical time
and the kernel normalization are unchanged. No private proof is adapted.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedTagIdentification
open Set Filter MeasureTheory Measure Euler PrescribedExteriorTagTransport
open scoped Topology

theorem nonneg_spacetime {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hpos : ∀ᵐa∂(volume : Measure Plane),0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),0 ≤ μ p.1 p.2 := by
  let f := Function.uncurry μ
  have hm : MeasurableSet {p : ℝ × Plane | 0 ≤ hμ.mk f p} :=
    measurableSet_le measurable_const hμ.measurable_mk
  have hs : ∀ᵐt∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ∀ᵐx∂(volume : Measure Plane),0 ≤ hμ.mk f (t,x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_ae_of_ae_prod hμ.ae_eq_mk] with t ht he
    have hp := (ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htransport t ht) (memLp_one_iff_integrable.mp h1) hpos).2.1
    filter_upwards [he,hp] with x hx hxpos
    rwa [←hx]
  have hprod := (ae_prod_iff_ae_ae hm).mpr hs
  filter_upwards [hμ.ae_eq_mk,hprod] with p hp hn
  change 0 ≤ Function.uncurry μ p
  rw [hp]
  exact hn

section Compare
variable {T ε : ℝ} (hT : 0 < T)
variable {u X Y : ℝ → Plane → Plane}
variable (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
variable {μ μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
variable (htransport : Flow.ExactTransportOn T μ μ₀ X)
variable (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
variable (hpos : ∀ᵐa∂(volume : Measure Plane),0 ≤ μ₀ a)
variable (hμ : AEMeasurable (Function.uncurry μ)
  (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
variable {Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
variable (hfield : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
  0 < μ p.1 p.2 → u p.1 p.2=canonicalVelocity (density ε μ p.1) p.2+StreamTestDerivatives.streamTest Pe p)
variable {XA YA : ℝ → Plane → Plane}
variable (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
  (PrescribedPatchWeakTransport.drift (density ε μA) (StreamTestDerivatives.streamTest Pe)) XA YA)
variable (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
variable (hμA : AEMeasurable (Function.uncurry μA)
  (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))

include hT hflow htransport h1 hTop hc hpos hμ hPe hcPe hfield hflowA htransportA hμA

theorem scaled_eq_of_candidate : ∀t∈Icc (0 : ℝ) T,
    density ε μ t=ᵐ[volume]density ε μA t ∧
      canonicalVelocity (density ε μ t)=canonicalVelocity (density ε μA t) := by
  have hposμ := nonneg_spacetime hflow htransport h1 hpos hμ
  have hf : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2=canonicalVelocity (density ε μ p.1) p.2+
        StreamTestDerivatives.streamTest Pe p := by
    filter_upwards [hfield,hposμ] with p hp hn
    intro hne
    exact hp (lt_of_le_of_ne hn (Ne.symm hne))
  obtain ⟨Z,Q,haux,_,htr,_⟩ := exists_auxiliary hT ε hflow htransport h1 hTop hpos hμ hPe hcPe hf
  have htrA : Flow.ExactTransportOn T (density ε μA) (ε • μ₀) XA := by
    intro t ht
    filter_upwards [htransportA t ht] with a ha
    change ε*μA t (XA t a)=ε*μ₀ a
    rw [ha]
  have hJ : AEStronglyMeasurable (Function.uncurry (density ε μ))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    hμ.aestronglyMeasurable.const_smul ε
  have hJA : AEStronglyMeasurable (Function.uncurry (density ε μA))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    hμA.aestronglyMeasurable.const_smul ε
  exact IntervalPrescribedPatchUniqueness.density_eq_of_flows hT hPe hcPe haux hflowA htr htrA
    (h1.const_smul ε) (hTop.const_smul ε) (hc.smul_left (f:=fun _=>ε)) hJ hJA

theorem eq_of_candidate (hε : ε ≠ 0) : ∀t∈Icc (0 : ℝ) T,
    μ t=ᵐ[volume]μA t ∧ canonicalVelocity (μ t)=canonicalVelocity (μA t) := by
  have hEq := scaled_eq_of_candidate hT hflow htransport h1 hTop hc hpos hμ hPe hcPe hfield
    hflowA htransportA hμA
  intro t ht
  have he : μ t=ᵐ[volume]μA t := by
    filter_upwards [(hEq t ht).1] with x hx
    exact mul_left_cancel₀ hε hx
  refine ⟨he,?_⟩
  funext x
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

end Compare
end EulerLean.Patch.PrescribedTagIdentification
