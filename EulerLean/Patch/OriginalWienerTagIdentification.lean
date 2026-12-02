import EulerLean.Patch.CommonExteriorTagIdentification
import EulerLean.Patch.PrescribedTagExteriorChange

/-!
# Identify an original material tag with the SAME constructed Wiener patch

Source PDF86–87. The analytic local-exterior factory has already selected
actual g, c, its small-tube compact stream PeA, and the physical RLF that
transports the literal unsigned radial density from the SAME initial tag.
The original material tag has its own arbitrary physical RLF and only a
local canonical-self plus exterior decomposition on a fixed larger ball.

The larger compact stream Pe is genuinely constructed from the original
smooth divergence-free exterior on its closed fixed 2r slab. Conserved
canonical norms, a compact local exterior bound, actual trajectory AC
and a true first-exit argument derive a positive original-carrier prefix.
The common core interval is min(T,tau/eta^2); no physical PDE, field,
map, parameter path or phase is rescaled or reselected. Both original
flows and transports are restricted in their ORIGINAL physical time.

Actual radial geometry proves the candidate's 2*eta carrier and puts it
inside the larger matching ball. Both extensions agree with the original
V there. The two-exterior adapter constructs a larger-stream RLF carrying
the SAME candidate before fixed-exterior uniqueness identifies it with
the original tag at EVERY physical closed time. Measurable modifications
justify all section-to-product active-set transfers. No compact stream,
current carrier, speed, active field agreement or original-tag equality
is supplied as a conclusion-shaped input to the final wrapper.

Actual candidate flow/transport and chart regularity are honest outputs
of LocalExteriorPhysicalPatchTransport; this leaf does not construct a
second candidate. The first-moment companion derives genuine weighted
integrability before the literal original centroid identity. The common
prefix is qualitative/data-dependent, not a uniform-in-eta Lemma3.4
lifetime or a proportional same-disk difference estimate. Curl outside
the agreement region is retained by the certified uniqueness theorem.
-/

noncomputable section
namespace EulerLean.Patch.OriginalWienerTagIdentification
open Set Filter MeasureTheory Euler
open scoped Topology

theorem exists_common_prefix {ρ η T Ptime r radius ε : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hT : 0 < T) (hPtime : 0 < Ptime)
    (hε : ε ≠ 0) {b : Plane} (hRadius : 0 ≤ radius ∧ radius < r)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn Ptime u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn Ptime μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hs : ∀ᵐ a ∂(volume : Measure Plane), a ∉ Metric.closedBall b radius → μ₀ a = 0)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 Ptime)).prod (volume : Measure Plane)))
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1,z)) p.2).toLinearMap = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b (2*r), (t,x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b r,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V (t,x))
    {g : ℝ → WeightedWienerSpace.Space ℤ} {c : ℝ → Plane}
    (hg : ContinuousOn g (Icc 0 T)) (hcPath : ContinuousOn c (Icc 0 T))
    (hsmall : ∀ s ∈ Icc (0 : ℝ) T, ‖g s‖ < 1/64)
    (hCenter : ∀ s ∈ Icc (0 : ℝ) T, ‖c s-b‖+2*η ≤ r)
    {PeA : ℝ × Plane → ℝ} {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (WienerPhysicalDensityFlow.density hρ.le ε η g c)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn (η^2*T)
      (WienerPhysicalDensityFlow.density hρ.le 1 η g c) μ₀ XA)
    {NA : Set (ℝ × Plane)} (hNA : IsOpen NA)
    (hTubeA : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (c s) (2*η), (η^2*s,x) ∈ NA)
    (heA : EqOn (StreamTestDerivatives.streamTest PeA) V NA) :
    ∃ s > 0, s ≤ T ∧ η^2*s ≤ Ptime ∧
      ∀ t ∈ Icc (0 : ℝ) (η^2*s),
        μ t =ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c t ∧
        canonicalVelocity (μ t) =
          canonicalVelocity (WienerPhysicalDensityFlow.density hρ.le 1 η g c t) := by
  obtain ⟨Pe,N,τ,hPe,hcPe,hN,_,hTN,he,_,hτ,hτP,hcarrier,_⟩ :=
    CommonExteriorTagIdentification.exists_identification_window hPtime hRadius hε b
      hflow htransport h1 hTop hc hpos hs hμ hS hV hdiv hTube hfield
  let s := min T (τ/η^2)
  have hs0 : 0 < s := lt_min hT (div_pos hτ (sq_pos_of_pos hη))
  have hsT : s ≤ T := min_le_left _ _
  have hphysicalτ : η^2*s ≤ τ := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hη)).mp (min_le_right T (τ/η^2))
    simpa only [mul_comm] using hh
  have hphysicalP : η^2*s ≤ Ptime := hphysicalτ.trans hτP
  have hphysicalT : η^2*s ≤ η^2*T := mul_le_mul_of_nonneg_left hsT (sq_nonneg η)
  have hphysical0 : 0 ≤ η^2*s := (mul_pos (sq_pos_of_pos hη) hs0).le
  have hμsmall : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 (η^2*s))).prod (volume : Measure Plane)) :=
    hμ.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl hphysicalP) le_rfl) le_rfl)
  have hactive := CommonExteriorTagIdentification.active_mem_closedBall hμsmall
    (fun t ht => hcarrier t ⟨ht.1,ht.2.trans hphysicalτ⟩)
  have hf : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 (η^2*s))).prod (volume : Measure Plane)),
      0 < μ p.1 p.2 → u p.1 p.2 =
        canonicalVelocity (PrescribedExteriorTagTransport.density ε μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),hactive]
      with p ht hp
    intro hn
    have htP : p.1 ∈ Icc (0 : ℝ) Ptime := ⟨ht.1,ht.2.trans hphysicalP⟩
    rw [hfield p.1 htP p.2 (hp hn.ne'),he (hTN p.1 htP p.2 (hp hn.ne'))]
  refine ⟨s,hs0,hsT,hphysicalP,?_⟩
  exact PrescribedTagExteriorChange.wiener_eq_of_candidate hρ hη hs0 hε
    (hg.mono (Icc_subset_Icc le_rfl hsT)) (hcPath.mono (Icc_subset_Icc le_rfl hsT))
    (fun t ht => hsmall t ⟨ht.1,ht.2.trans hsT⟩)
    (fun t ht => hCenter t ⟨ht.1,ht.2.trans hsT⟩)
    (hflow.restrict hphysical0 hphysicalP) (htransport.restrict hphysicalP)
    h1 hTop hc hpos hμsmall hPe hcPe hf
    (hflowA.restrict hphysical0 hphysicalT) (htransportA.restrict hphysicalT) hNA hN
    (fun t ht => hTubeA t ⟨ht.1,ht.2.trans hsT⟩)
    (fun t ht => hTN t ⟨ht.1,ht.2.trans hphysicalP⟩) heA he

theorem first_moment_of_identification {ρ η t : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η)
    (g : ℝ → WeightedWienerSpace.Space ℤ) (c : ℝ → Plane)
    (hsmall : ‖g (t/η^2)‖ ≤ 1/64)
    (hHigh : WienerProjections.low (g (t/η^2)) = 0)
    (hReal : WienerReality.reality (g (t/η^2)) = g (t/η^2))
    {μ : Plane → ℝ} (he : μ =ᵐ[volume] WienerPhysicalDensityFlow.density hρ 1 η g c t) :
    Integrable (fun x : Plane => μ x • x) volume ∧
      (∫ x : Plane, μ x • x) = c (t/η^2) := by
  have hm := WienerPhysicalCentroid.physical_density_first_moment hρ hη 1 g c hsmall hHigh hReal
  have hr : (fun x : Plane => μ x • x) =ᵐ[volume]
      fun x => WienerPhysicalDensityFlow.density hρ 1 η g c t x • x :=
    he.mono (fun x hx => congrArg (fun a : ℝ => a • x) hx)
  refine ⟨hm.1.congr hr.symm,?_⟩
  exact (integral_congr_ae hr).trans (by simpa only [one_smul] using hm.2)

end EulerLean.Patch.OriginalWienerTagIdentification
