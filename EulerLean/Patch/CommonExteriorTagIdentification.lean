import EulerLean.Patch.ContinuousCompactExteriorExtension
import EulerLean.Patch.ShortTimeTransportCarrier
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Patch.CarrierFieldLocalization
import EulerLean.Patch.PrescribedTagIdentification

/-!
# One larger compact exterior and identification of the original tag

Source PDF86–87, the common-carrier step before fixed-exterior uniqueness.
A genuine smooth divergence-free exterior near the CLOSED fixed 2r ball
on the original physical interval supplies ONE compact smooth stream.
Its field and full joint first derivative agree on an OPEN neighborhood
of the entire fixed r ball, rather than only an analytic 2*eta tube.
The stream is chosen before any candidate patch or shorter interval.

The original arbitrary RLF transports the actual bounded compact initial
tag. Its conserved finite canonical norms and the exterior's bound on a
genuine compact slab derive a local physical speed. Actual active-label
AC and the proved first-exit argument then give a positive prefix on
which the original tag remains in the SAME fixed r ball. No future
carrier, original speed, centroid regularity or auxiliary flow is an input.

Closed carriers are promoted to genuine product-AE active membership
only after replacing the jointly AE measurable original density by its
measurable modification. The measurable closed-ball predicate justifies
reverse Fubini. The actual carrier and open stream agreement then supply
the active field equality for certified prescribed-tag identification.
ANY actual candidate for this SAME compact stream on ANY smaller prefix,
transporting the SAME initial density, equals the original tag at EVERY
closed physical time. The original maps/field/density are not replaced.

The final window is qualitative and may depend on the full initial and
exterior data; no uniform-in-eta source lifetime or complete Lemma3.4 is
claimed. The selected candidate comparison is also usable with a carrier
proved independently on a longer interval. Candidate RLF/transport are
honest actual-solution inputs, to be constructed by the analytic patch
factory. No candidate, desired PDE, energy law or deformation estimate is
assumed in place of its proof. The compact exterior may have curl outside
its agreement region. K has no 1/(2*pi) normalization.
-/

noncomputable section
namespace EulerLean.Patch.CommonExteriorTagIdentification
open Set Filter MeasureTheory Euler
open scoped Topology

theorem exists_stream {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (b : Plane)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1,z)) p.2).toLinearMap = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b (2*r), (t,x) ∈ S) :
    ∃ (Pe : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)),
      ContDiff ℝ (⊤ : ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N ⊆ S ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, (t,x) ∈ N) ∧
      EqOn (StreamTestDerivatives.streamTest Pe) V N ∧
      EqOn (fderiv ℝ (StreamTestDerivatives.streamTest Pe)) (fderiv ℝ V) N := by
  let c : Unit → ℝ → Plane := fun _ _ => b
  have hc (i : Unit) : ContinuousOn (c i) (Icc (0 : ℝ) T) := continuousOn_const
  have hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Unit, i ≠ j → 16*r ≤ ‖c i t-c j t‖ := by
    intro t ht i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have hTu : ClusterSupportTube.tube c T (2*r) ⊆ S := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨ht,hx⟩ := (ClusterSupportTube.mem_componentTube_iff c i T (2*r) p).mp hi
    exact hTube p.1 ht p.2 hx
  obtain ⟨Pe,W,N,hPe,hcPe,hW,_,_,_,_,hN,hTN,hNS,he,hD,_⟩ :=
    ContinuousCompactExteriorExtension.exists_compact_exterior hT hr
      (by positivity : 0 < 16*r) (by linarith : r ≤ 16*r/16)
      hc hsep hS hV hdiv hTu
  refine ⟨Pe,N,hPe,hcPe,hN,hNS,?_,?_,?_⟩
  · intro t ht x hx
    exact hTN (ClusterSupportTube.mem_tube c () ht hx)
  · simpa only [hW] using he
  · simpa only [hW] using hD

theorem exists_carrier_prefix {T ρ r : ℝ} (hT : 0 < T)
    (hρ : 0 ≤ ρ ∧ ρ < r) (ε : ℝ) (b : Plane)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hs : ∀ᵐ a ∂(volume : Measure Plane), a ∉ Metric.closedBall b ρ → μ₀ a = 0)
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)}
    (hV : ContinuousOn V S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, (t,x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V (t,x)) :
    ∃ τ > 0, τ ≤ T ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b r → μ t x = 0 := by
  let eps : Unit → ℝ := fun _ => ε
  let m : Unit → ℝ → Plane → ℝ := fun _ => μ
  let m₀ : Unit → Plane → ℝ := fun _ => μ₀
  have he : ClusterVarianceDynamics.clusterVorticity eps m =
      PrescribedExteriorTagTransport.density ε μ := by
    funext t x
    simp only [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity,
      eps,m,PrescribedExteriorTagTransport.density,Fintype.sum_unique]
  obtain ⟨_,Uc,hUc,_,_,_,_,_,hK,_⟩ :=
    TransportedClusterCanonicalRegularity.source_field_inputs hT.le eps hflow
      (fun _ : Unit => htransport) (fun _ : Unit => h1) (fun _ : Unit => hTop)
  have hcompact : IsCompact (Icc (0 : ℝ) T ×ˢ Metric.closedBall b r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨Uv,hUv⟩ := hcompact.exists_bound_of_continuousOn (hV.mono (by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact hTube t ht x hx))
  let U := Uc+max Uv 0
  have hU : 0 ≤ U := add_nonneg hUc (le_max_right _ _)
  have hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, ‖u t x‖ ≤ U := by
    intro t ht x hx
    rw [hfield t ht x hx]
    apply (norm_add_le _ _).trans
    exact add_le_add (by
      have hk := hK t ht x
      change ‖canonicalVelocity (ClusterVarianceDynamics.clusterVorticity eps m t) x‖ ≤ Uc at hk
      rw [he] at hk
      exact hk)
      ((hUv (t,x) ⟨ht,hx⟩).trans (le_max_left _ _))
  let τ := min T ((r-ρ)/(2*(U+1)))
  have hden : 0 < 2*(U+1) := by positivity
  have hτ : 0 < τ := lt_min hT (div_pos (sub_pos.mpr hρ.2) hden)
  have hτT : τ ≤ T := min_le_left _ _
  have hsmall : ρ+U*τ < r := by
    have hb := (le_div_iff₀ hden).mp (min_le_right T ((r-ρ)/(2*(U+1))))
    change τ*(2*(U+1)) ≤ r-ρ at hb
    nlinarith only [hb,hτ.le,hρ.2]
  have hcarrier := ShortTimeTransportCarrier.fixed_carrier hflow htransport
    ⟨hτ.le,hτT⟩ hρ hU hs
    (fun t ht x hx => hspeed t ⟨ht.1,ht.2.trans hτT⟩ x hx) hsmall
  refine ⟨τ,hτ,hτT,?_⟩
  intro t ht
  filter_upwards [hcarrier t ht] with x hx
  intro hout
  apply hx
  intro hin
  apply hout
  exact Metric.closedBall_subset_closedBall
    (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hU,hsmall.le]) hin

theorem active_mem_closedBall {T r : ℝ} {b : Plane} {μ : ℝ → Plane → ℝ}
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b r → μ t x = 0) :
    ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → p.2 ∈ Metric.closedBall b r := by
  let f := Function.uncurry μ
  have hm : MeasurableSet {p : ℝ × Plane | hμ.mk f p = 0 ∨ p.2 ∈ Metric.closedBall b r} :=
    (measurableSet_eq_fun hμ.measurable_mk measurable_const).union
      (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd)
  have hsections : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ∀ᵐ x ∂(volume : Measure Plane), hμ.mk f (t,x) = 0 ∨ x ∈ Metric.closedBall b r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ae_of_ae_prod hμ.ae_eq_mk] with t ht he
    filter_upwards [he,hs t ht] with x hx hsx
    by_cases hn : μ t x = 0
    · exact Or.inl (hx.symm.trans hn)
    · exact Or.inr (by_contra fun ho => hn (hsx ho))
  have hprod := (Measure.ae_prod_iff_ae_ae hm).mpr hsections
  filter_upwards [hμ.ae_eq_mk,hprod] with p hp hm
  intro hn
  exact hm.resolve_left (fun hz => hn (hp.trans hz))

theorem eq_of_candidate {T τ r ε : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hε : ε ≠ 0)
    {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    {V : ℝ × Plane → Plane} {N : Set (ℝ × Plane)}
    (hTube : ∀ t ∈ Icc (0 : ℝ) τ, ∀ x ∈ Metric.closedBall b r, (t,x) ∈ N)
    (he : EqOn (StreamTestDerivatives.streamTest Pe) V N)
    (hs : ∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b r → μ t x = 0)
    (hfield : ∀ t ∈ Icc (0 : ℝ) τ, ∀ x ∈ Metric.closedBall b r,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V (t,x))
    {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn τ
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest Pe)) XA YA)
    (htransportA : Flow.ExactTransportOn τ μA μ₀ XA)
    (hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 τ)).prod (volume : Measure Plane))) :
    ∀ t ∈ Icc (0 : ℝ) τ, μ t =ᵐ[volume] μA t ∧
      canonicalVelocity (μ t) = canonicalVelocity (μA t) := by
  have hμτ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 τ)).prod (volume : Measure Plane)) :=
    hμ.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl hτT) le_rfl) le_rfl)
  have hsection := active_mem_closedBall hμτ hs
  have hf : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 τ)).prod (volume : Measure Plane)),
      0 < μ p.1 p.2 → u p.1 p.2 =
        canonicalVelocity (PrescribedExteriorTagTransport.density ε μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),hsection]
      with p ht hx
    intro hn
    rw [hfield p.1 ht p.2 (hx hn.ne'),he (hTube p.1 ht p.2 (hx hn.ne'))]
  exact PrescribedTagIdentification.eq_of_candidate hτ (hflow.restrict hτ.le hτT)
    (htransport.restrict hτT) h1 hTop hc hpos hμτ hPe hcPe hf hflowA htransportA hμA hε

theorem exists_identification_window {T ρ r ε : ℝ} (hT : 0 < T)
    (hρ : 0 ≤ ρ ∧ ρ < r) (hε : ε ≠ 0) (b : Plane)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ a)
    (hs : ∀ᵐ a ∂(volume : Measure Plane), a ∉ Metric.closedBall b ρ → μ₀ a = 0)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {V : ℝ × Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1,z)) p.2).toLinearMap = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b (2*r), (t,x) ∈ S)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V (t,x)) :
    ∃ (Pe : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)) (τ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N ⊆ S ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, (t,x) ∈ N) ∧
      EqOn (StreamTestDerivatives.streamTest Pe) V N ∧
      EqOn (fderiv ℝ (StreamTestDerivatives.streamTest Pe)) (fderiv ℝ V) N ∧
      0 < τ ∧ τ ≤ T ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall b r → μ t x = 0) ∧
      ∀ (s : ℝ), 0 < s → s ≤ τ → ∀ (μA : ℝ → Plane → ℝ) (XA YA : ℝ → Plane → Plane),
        Flow.IsInvertibleRegularLagrangianFlowOn s
          (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
            (StreamTestDerivatives.streamTest Pe)) XA YA →
        Flow.ExactTransportOn s μA μ₀ XA →
        AEMeasurable (Function.uncurry μA)
          (((volume : Measure ℝ).restrict (Icc 0 s)).prod (volume : Measure Plane)) →
        ∀ t ∈ Icc (0 : ℝ) s, μ t =ᵐ[volume] μA t ∧
          canonicalVelocity (μ t) = canonicalVelocity (μA t) := by
  have hr : 0 < r := hρ.1.trans_lt hρ.2
  obtain ⟨Pe,N,hPe,hcPe,hN,hNS,hTN,he,hD⟩ := exists_stream hT.le hr b hS hV hdiv hTube
  have hTr : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall b r, (t,x) ∈ S := by
    intro t ht x hx
    exact hTube t ht x (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2*r) hx)
  obtain ⟨τ,hτ,hτT,hcarrier⟩ := exists_carrier_prefix hT hρ ε b hflow htransport
    h1 hTop hs hV.continuousOn hTr hfield
  refine ⟨Pe,N,τ,hPe,hcPe,hN,hNS,hTN,he,hD,hτ,hτT,hcarrier,?_⟩
  intro s hs0 hsτ μA XA YA hflowA htransportA hμA
  exact eq_of_candidate hs0 (hsτ.trans hτT) hε hflow htransport h1 hTop hc hpos hμ
    hPe hcPe (fun t ht => hTN t ⟨ht.1,ht.2.trans (hsτ.trans hτT)⟩) he
    (fun t ht => hcarrier t ⟨ht.1,ht.2.trans hsτ⟩)
    (fun t ht => hfield t ⟨ht.1,ht.2.trans (hsτ.trans hτT)⟩) hflowA htransportA hμA

end EulerLean.Patch.CommonExteriorTagIdentification
