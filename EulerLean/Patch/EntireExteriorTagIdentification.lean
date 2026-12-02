import EulerLean.Patch.FixedTransportedCarrier
import EulerLean.Patch.CommonExteriorTagIdentification
import EulerLean.Patch.PrescribedTagExteriorChange

/-!
# Identify the original tag on the ENTIRE supplied analytic interval

Source PDF86–87, removal of the original-tag carrier stop. The original
arbitrary RLF transports the actual bounded compact initial tag. Its
conserved canonical norms and the original exterior's genuine compact
slab bound derive a finite local original speed. Strong L1 transport
makes the fixed-ball good-prefix set closed. The initial good prefix,
actual maximum and right restart extension are all proved, not supplied.

On EACH actual stopped prefix, the two-exterior localization constructs a
larger-stream flow carrying the SAME analytic candidate. Fixed-exterior
nonlinear uniqueness identifies that candidate with the original tag.
The candidate's strict interior carrier therefore improves the endpoint;
the proved restart argument contradicts any maximum before the supplied
analytic endpoint. Applying uniqueness once more on the full interval
returns density equality at EVERY closed physical time and everywhere
canonical self-velocity equality. Individual velocities need not be L2.

The final Wiener application constructs the larger compact stream from
the ORIGINAL local smooth solenoidal field, and derives the candidate's
POINTWISE carrier from its literal eta^-2 translated radial indicator,
small actual chart and actual center confinement. Joint measurability is
derived from actual g/c continuity. The original tag has no supplied
future carrier, speed, compact exterior, active-field, good-prefix,
extension, stop-removal or identification certificate. The generic first
helper exposes actual-candidate carrier/agreement properties, which the
Wiener theorem discharges. Actual candidate RLF/transport are honest
outputs of LocalExteriorPhysicalPatchTransport.

The SAME g, c, PeA, original tag, original velocity and maps are retained.
The original physical interval eta^2*T is NOT shortened or rescaled.
This does not itself prove that the analytic interval is uniform in eta,
or the proportional same-disk difference/deformation bounds of Lemma3.4.
The compact exterior's curl outside the agreement region is retained.
-/

noncomputable section
namespace EulerLean.Patch.EntireExteriorTagIdentification
open Set Filter MeasureTheory Euler
open scoped Topology

theorem eq_of_actual_candidate {T ρ₀ ρ r ε : ℝ} (hT : 0 < T) (hε : ε ≠ 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < r) (hρ : 0 ≤ ρ ∧ ρ < r) {b : Plane}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hs : ∀ᵐ a ∂(volume : Measure Plane), a ∉ Metric.closedBall b ρ₀ → μ₀ a = 0)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {V : ℝ × Plane → Plane}
    (hV : ContinuousOn V (Icc (0 : ℝ) T ×ˢ Metric.closedBall b r))
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V (t,x))
    {PeA Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (he : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r,
      StreamTestDerivatives.streamTest Pe (t,x) = V (t,x))
    {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
    (hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hsA : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b ρ → μA t x = 0)
    (heA : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μA p.1 p.2 ≠ 0 → StreamTestDerivatives.streamTest PeA p =
        StreamTestDerivatives.streamTest Pe p) :
    ∀ t ∈ Icc (0 : ℝ) T, μ t =ᵐ[volume] μA t ∧
      canonicalVelocity (μ t) = canonicalVelocity (μA t) := by
  let eps : Unit → ℝ := fun _ => ε
  let m : Unit → ℝ → Plane → ℝ := fun _ => μ
  have hcluster : ClusterVarianceDynamics.clusterVorticity eps m =
      PrescribedExteriorTagTransport.density ε μ := by
    funext t x
    simp only [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity,
      eps,m,PrescribedExteriorTagTransport.density,Fintype.sum_unique]
  obtain ⟨_,Uc,hUc,_,_,_,_,_,hK,_⟩ :=
    TransportedClusterCanonicalRegularity.source_field_inputs hT.le eps hflow
      (fun _ : Unit => htransport) (fun _ : Unit => h1) (fun _ : Unit => hTop)
  obtain ⟨Uv,hUv⟩ := (isCompact_Icc.prod (isCompact_closedBall b r)).exists_bound_of_continuousOn hV
  let U := Uc+max Uv 0
  have hU : 0 ≤ U := add_nonneg hUc (le_max_right _ _)
  have hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, ‖u t x‖ ≤ U := by
    intro t ht x hx
    have hk := hK t ht x
    change ‖canonicalVelocity (ClusterVarianceDynamics.clusterVorticity eps m t) x‖ ≤ Uc at hk
    rw [hcluster] at hk
    rw [hfield t ht x hx]
    exact (norm_add_le _ _).trans (add_le_add hk ((hUv (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)))
  have hidentify (s : ℝ) (hs0 : 0 < s) (hsT : s ≤ T)
      (hcarrier : ∀ t ∈ Icc (0 : ℝ) s, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall b r → μ t x = 0) :
      ∀ t ∈ Icc (0 : ℝ) s, μ t =ᵐ[volume] μA t ∧
        canonicalVelocity (μ t) = canonicalVelocity (μA t) := by
    have hdom : (((volume : Measure ℝ).restrict (Icc 0 s)).prod (volume : Measure Plane)) ≤
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
      Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hsT) le_rfl) le_rfl
    have hμs := hμ.mono_measure hdom
    have hactive := CommonExteriorTagIdentification.active_mem_closedBall hμs hcarrier
    have hf : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 s)).prod (volume : Measure Plane)),
        0 < μ p.1 p.2 → u p.1 p.2 =
          canonicalVelocity (PrescribedExteriorTagTransport.density ε μ p.1) p.2+
            StreamTestDerivatives.streamTest Pe p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),hactive]
        with p ht hp
      intro hn
      have htT : p.1 ∈ Icc (0 : ℝ) T := ⟨ht.1,ht.2.trans hsT⟩
      rw [hfield p.1 htT p.2 (hp hn.ne'),he p.1 htT p.2 (hp hn.ne')]
    exact PrescribedTagExteriorChange.eq_of_candidate hs0 hε
      (hflow.restrict hs0.le hsT) (htransport.restrict hsT) h1 hTop hc hpos hμs hPe hcPe hf
      (hflowA.restrict hs0.le hsT) (htransportA.restrict hsT) (hμA.mono_measure hdom)
      (heA.filter_mono (ae_mono hdom))
  have hImprove (s : ℝ) (hs0 : 0 < s) (hsT : s ≤ T)
      (hcarrier : ∀ t ∈ Icc (0 : ℝ) s, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall b r → μ t x = 0) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b ρ → μ s x = 0 := by
    have hid := (hidentify s hs0 hsT hcarrier s ⟨hs0.le,le_rfl⟩).1
    filter_upwards [hid,hsA s ⟨hs0.le,hsT⟩] with x hx hsx
    intro hout
    exact hx.trans (hsx hout)
  have hcarrier := FixedTransportedCarrier.carrier_of_prefix_improvement hT hρ₀ hρ hU
    hflow htransport h1 hs hspeed hImprove
  exact hidentify T hT le_rfl hcarrier

theorem wiener_eq_entire {ρ η T ρ₀ ρA r ε : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hT : 0 < T) (hε : ε ≠ 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < r) (hρA : 0 ≤ ρA ∧ ρA < r) {b : Plane}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn (η^2*T) μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hs : ∀ᵐ a ∂(volume : Measure Plane), a ∉ Metric.closedBall b ρ₀ → μ₀ a = 0)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)))
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1,z)) p.2).toLinearMap = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) (η^2*T), ∀ x ∈ Metric.closedBall b (2*r), (t,x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) (η^2*T), ∀ x ∈ Metric.closedBall b r,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V (t,x))
    {g : ℝ → WeightedWienerSpace.Space ℤ} {c : ℝ → Plane}
    (hg : ContinuousOn g (Icc 0 T)) (hcPath : ContinuousOn c (Icc 0 T))
    (hsmall : ∀ s ∈ Icc (0 : ℝ) T, ‖g s‖ < 1/64)
    (hCenter : ∀ s ∈ Icc (0 : ℝ) T, ‖c s-b‖+2*η ≤ ρA)
    {PeA : ℝ × Plane → ℝ} {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (WienerPhysicalDensityFlow.density hρ.le ε η g c)
        (StreamTestDerivatives.streamTest PeA)) XA YA)
    (htransportA : Flow.ExactTransportOn (η^2*T)
      (WienerPhysicalDensityFlow.density hρ.le 1 η g c) μ₀ XA)
    {NA : Set (ℝ × Plane)}
    (hTubeA : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (c s) (2*η), (η^2*s,x) ∈ NA)
    (heA : EqOn (StreamTestDerivatives.streamTest PeA) V NA) :
    ∀ t ∈ Icc (0 : ℝ) (η^2*T),
      μ t =ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c t ∧
      canonicalVelocity (μ t) =
        canonicalVelocity (WienerPhysicalDensityFlow.density hρ.le 1 η g c t) := by
  have hphysical : 0 < η^2*T := mul_pos (sq_pos_of_pos hη) hT
  have hr : 0 < r := hρA.1.trans_lt hρA.2
  obtain ⟨Pe,N,hPe,hcPe,_,_,hTN,he,_⟩ :=
    CommonExteriorTagIdentification.exists_stream hphysical.le hr b hS hV hdiv hTube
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
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (η^2*T)) (x : Plane) (hn : μA t x ≠ 0) :
      x ∈ Metric.closedBall (c (t/η^2)) (2*η) := by
    by_contra hout
    apply hn
    change 1*TranslatedRadialDensityPath.density η (c (t/η^2))
      (WienerRadialChart.radius hρ.le (WienerAreaChart.coordinate hρ.le (g (t/η^2)))) x = 0
    rw [one_mul]
    apply WienerPhysicalCentroid.physical_carrier hη
      (fun θ => (WienerRadiusGeometry.radius_bounds hρ.le _
        (hsmall _ (WienerPhysicalDensityFlow.clock_mem hη ht)).le θ).2)
    simpa only [mul_comm η 2] using hout
  have hfixed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (η^2*T)) (x : Plane) (hn : μA t x ≠ 0) :
      x ∈ Metric.closedBall b ρA :=
    Metric.closedBall_subset_closedBall' (by
      simpa only [dist_eq_norm,add_comm] using
        hCenter (t/η^2) (WienerPhysicalDensityFlow.clock_mem hη ht)) (hball t ht x hn)
  have hsA : ∀ t ∈ Icc (0 : ℝ) (η^2*T), ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b ρA → μA t x = 0 := by
    intro t ht
    exact Eventually.of_forall (fun x hx => by_contra (fun hn => hx (hfixed t ht x hn)))
  have hmatch : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)),
      μA p.1 p.2 ≠ 0 → StreamTestDerivatives.streamTest PeA p =
        StreamTestDerivatives.streamTest Pe p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p ht
    intro hn
    have hclock : η^2*(p.1/η^2)=p.1 := by field_simp
    have hpA : p ∈ NA := by
      simpa only [hclock] using hTubeA (p.1/η^2) (WienerPhysicalDensityFlow.clock_mem hη ht)
        p.2 (hball p.1 ht p.2 hn)
    have hpN := hTN p.1 ht p.2
      (Metric.closedBall_subset_closedBall hρA.2.le (hfixed p.1 ht p.2 hn))
    exact (heA hpA).trans (he hpN).symm
  have hVC : ContinuousOn V (Icc (0 : ℝ) (η^2*T) ×ˢ Metric.closedBall b r) := by
    apply hV.continuousOn.mono
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact hTube t ht x (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2*r) hx)
  exact eq_of_actual_candidate hphysical hε hρ₀ hρA hflow htransport h1 hTop hc hpos hs hμ
    hVC hfield hPe hcPe (fun t ht x hx => he (hTN t ht x hx)) hflowA' htransportA hμA hsA hmatch

end EulerLean.Patch.EntireExteriorTagIdentification
