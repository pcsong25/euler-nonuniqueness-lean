import EulerLean.Patch.PrescribedTagIdentification
import EulerLean.Patch.CarrierFieldLocalization
import EulerLean.Patch.WienerPhysicalCentroid

/-!
# Change the compact exterior while preserving the SAME actual patch

Source PDF86–87, the common-exterior identification step. The original
analytic paths and probability density have already been constructed for
one compact stream PeA. Agreement of its field with a larger compact
stream Pe is required ONLY on the candidate's active carrier. The proved
weighted-label localization constructs an actual Pe RLF transporting the
SAME candidate before prescribed-exterior uniqueness is applied. Neither
original flow is declared globally congruent to the new velocity.

Thus the arbitrary original tag, localized under Pe, can be identified
with the SAME analytic candidate initially constructed under PeA. Both
actual flows transport the SAME initial datum. All current norms, coarse
support, relative-energy and correction terms are derived by the proved
localization and nonlinear uniqueness theorems, not supplied as inputs.
The compact extensions may have curl outside their agreement regions.

The final Wiener application proves its candidate carrier from the
LITERAL eta^-2 translated radial indicator and actual small chart bound.
Joint candidate measurability follows from the actual continuous paths.
A true closed-ball inclusion puts that 2*eta tube in the larger fixed
matching ball. The two original open agreement neighborhoods then give
genuine product-AE field equality by measurable-modification/Fubini.
No candidate-carrier certificate is assumed in this source application.
The SAME g, c and density are retained, and the physical clock eta^2*s,
sign epsilon and kernel normalization are unchanged.

Actual candidate RLF and transport remain honest actual-solution inputs,
provided by LocalExteriorPhysicalPatchTransport. The original-tag active
field identity and larger-ball agreement are supplied by the separately
proved common-carrier localization. This leaf does not establish a
uniform source lifetime, deformation difference bound or full Lemma3.4.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedTagExteriorChange
open Set Filter MeasureTheory Euler
open scoped Topology

theorem exists_auxiliary {T ε : ℝ} (hT : 0 < T)
    {μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} {XA YA : ℝ → Plane → Plane}
    {PeA Pe : ℝ × Plane → ℝ}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (he : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μA p.1 p.2 ≠ 0 → StreamTestDerivatives.streamTest PeA p =
        StreamTestDerivatives.streamTest Pe p) :
    ∃ Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T
        (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
          (StreamTestDerivatives.streamTest Pe)) Z Q ∧
      Flow.ExactTransportOn T μA μ₀ Z ∧
      Flow.ExactTransportOn T (PrescribedExteriorTagTransport.density ε μA) (ε • μ₀) Z ∧
      ∀ᵐ a ∂(volume : Measure Plane), μ₀ a ≠ 0 → ∀ t ∈ Icc (0 : ℝ) T, XA t a = Z t a := by
  apply PrescribedExteriorTagTransport.exists_auxiliary hT ε hflowA htransportA h1 hTop hpos hμA hPe hcPe
  filter_upwards [he] with p hp
  intro hn
  change canonicalVelocity (PrescribedExteriorTagTransport.density ε μA p.1) p.2+
    StreamTestDerivatives.streamTest PeA p = _
  rw [hp hn]

theorem eq_of_candidate {T ε : ℝ} (hT : 0 < T) (hε : ε ≠ 0)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {PeA Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      0 < μ p.1 p.2 → u p.1 p.2 =
        canonicalVelocity (PrescribedExteriorTagTransport.density ε μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p)
    {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
    (hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (he : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μA p.1 p.2 ≠ 0 → StreamTestDerivatives.streamTest PeA p =
        StreamTestDerivatives.streamTest Pe p) :
    ∀ t ∈ Icc (0 : ℝ) T, μ t =ᵐ[volume] μA t ∧
      canonicalVelocity (μ t) = canonicalVelocity (μA t) := by
  obtain ⟨Z,Q,haux,htr,_,_⟩ := exists_auxiliary hT hflowA htransportA h1 hTop hpos hμA hPe hcPe he
  exact PrescribedTagIdentification.eq_of_candidate hT hflow htransport h1 hTop hc hpos hμ
    hPe hcPe hfield haux htr hμA hε

theorem eq_of_candidate_on_open {T ε : ℝ} (hT : 0 < T) (hε : ε ≠ 0)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {PeA Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      0 < μ p.1 p.2 → u p.1 p.2 =
        canonicalVelocity (PrescribedExteriorTagTransport.density ε μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p)
    {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
    (hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {N : Set (ℝ × Plane)} (hN : IsOpen N)
    (hsections : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μA t x ≠ 0 → (t,x) ∈ N)
    (he : EqOn (StreamTestDerivatives.streamTest PeA) (StreamTestDerivatives.streamTest Pe) N) :
    ∀ t ∈ Icc (0 : ℝ) T, μ t =ᵐ[volume] μA t ∧
      canonicalVelocity (μ t) = canonicalVelocity (μA t) := by
  apply eq_of_candidate hT hε hflow htransport h1 hTop hc hpos hμ hPe hcPe hfield
    hflowA htransportA hμA
  filter_upwards [CarrierFieldLocalization.ae_mem_open_of_sections hμA hN hsections] with p hp
  intro hn
  exact he (hp hn)

theorem wiener_eq_of_candidate {ρ η T r ε : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hT : 0 < T)
    (hε : ε ≠ 0) {g : ℝ → WeightedWienerSpace.Space ℤ} {c : ℝ → Plane}
    (hg : ContinuousOn g (Icc 0 T)) (hcPath : ContinuousOn c (Icc 0 T))
    (hsmall : ∀ s ∈ Icc (0 : ℝ) T, ‖g s‖ < 1/64)
    {b : Plane} (hCenter : ∀ s ∈ Icc (0 : ℝ) T, ‖c s-b‖+2*η ≤ r)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn (η^2*T) μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)))
    {PeA Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (hfield : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)),
      0 < μ p.1 p.2 → u p.1 p.2 =
        canonicalVelocity (PrescribedExteriorTagTransport.density ε μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p)
    {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (WienerPhysicalDensityFlow.density hρ.le ε η g c)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn (η^2*T)
      (WienerPhysicalDensityFlow.density hρ.le 1 η g c) μ₀ XA)
    {V : ℝ × Plane → Plane} {NA N : Set (ℝ × Plane)} (hNA : IsOpen NA) (hN : IsOpen N)
    (hTubeA : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (c s) (2*η), (η^2*s,x) ∈ NA)
    (hTube : ∀ t ∈ Icc (0 : ℝ) (η^2*T), ∀ x ∈ Metric.closedBall b r, (t,x) ∈ N)
    (heA : EqOn (StreamTestDerivatives.streamTest PeA) V NA)
    (he : EqOn (StreamTestDerivatives.streamTest Pe) V N) :
    ∀ t ∈ Icc (0 : ℝ) (η^2*T),
      μ t =ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c t ∧
      canonicalVelocity (μ t) =
        canonicalVelocity (WienerPhysicalDensityFlow.density hρ.le 1 η g c t) := by
  let μA := WienerPhysicalDensityFlow.density hρ.le 1 η g c
  have hω : PrescribedExteriorTagTransport.density ε μA =
      WienerPhysicalDensityFlow.density hρ.le ε η g c := by
    funext t x
    simp only [PrescribedExteriorTagTransport.density,μA,WienerPhysicalDensityFlow.density,one_mul]
  have hflowA' : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest PeA)) XA YA := by
    simpa only [hω] using hflowA
  have hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) :=
    (WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg hcPath hsmall (ε:=1)).aemeasurable
  apply eq_of_candidate_on_open (mul_pos (sq_pos_of_pos hη) hT) hε hflow htransport
    h1 hTop hc hpos hμ hPe hcPe hfield hflowA' htransportA hμA (hNA.inter hN)
  · intro t ht
    exact Eventually.of_forall (fun x hn => by
      have hs := WienerPhysicalDensityFlow.clock_mem hη ht
      have hball : x ∈ Metric.closedBall (c (t/η^2)) (2*η) := by
        by_contra hout
        apply hn
        change 1*TranslatedRadialDensityPath.density η (c (t/η^2))
          (WienerRadialChart.radius hρ.le (WienerAreaChart.coordinate hρ.le (g (t/η^2)))) x=0
        rw [one_mul]
        apply WienerPhysicalCentroid.physical_carrier hη
          (fun θ => (WienerRadiusGeometry.radius_bounds hρ.le _ (hsmall _ hs).le θ).2)
        simpa only [mul_comm η 2] using hout
      have hclock : η^2*(t/η^2)=t := by field_simp
      refine ⟨?_,?_⟩
      · simpa only [hclock] using hTubeA (t/η^2) hs x hball
      · apply hTube t ht x
        exact Metric.closedBall_subset_closedBall'
          (by simpa only [dist_eq_norm,add_comm] using hCenter (t/η^2) hs) hball)
  · intro p hp
    exact (heA hp.1).trans (he hp.2).symm

end EulerLean.Patch.PrescribedTagExteriorChange
