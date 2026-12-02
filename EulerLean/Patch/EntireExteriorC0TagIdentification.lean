import EulerLean.Patch.FixedTransportedCarrier
import EulerLean.Patch.CommonExteriorTagIdentification
import EulerLean.Patch.PrescribedExteriorC0TagIdentification

/-!
# Original-tag identification on an entire supplied C0-exterior interval

Source PDF pp.86--87. A common compact scalar exterior needs only
spatially smooth slices and closed-time spatial gradient/Hessian C0.
Actual current canonical bounds and compact exterior bounds first give
the original local speed. On each genuine safe prefix, true C0 nonlinear
uniqueness identifies the SAME candidate and original tag. The candidate's
strict interior carrier improves the original endpoint; actual closed
good-prefix/restart compactness removes the original carrier stop.
No original future carrier, speed, norm, identification or stop-removal
certificate is input. Candidate flow/transport/carrier are honest outputs
of a separate actual construction. No temporal infinity, new phase,
time reset, global Euler claim or shortened final interval is introduced.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EntireExteriorC0TagIdentification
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
    {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hsPe : ∀ t∈Icc (0:ℝ) T, ∀ x∉K, Pe (t,x)=0)
    (hPe : ∀ t∈Icc (0:ℝ) T, ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (t,x)))
    (hG : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
      (Icc (0:ℝ) T ×ˢ univ))
    (hH : ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
      (Icc (0:ℝ) T ×ˢ univ))
    (hfield : ∀ t∈Icc (0:ℝ) T, ∀ x∈Metric.closedBall b r,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+
        StreamTestDerivatives.streamTest Pe (t,x))
    {XA YA : ℝ → Plane → Plane}
    (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density ε μA)
        (StreamTestDerivatives.streamTest Pe)) XA YA)
    (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
    (hμA : AEMeasurable (Function.uncurry μA)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hsA : ∀ t∈Icc (0:ℝ) T, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall b ρ → μA t x=0) :
    ∀ t∈Icc (0:ℝ) T, μ t=ᵐ[volume] μA t ∧ canonicalVelocity (μ t)=canonicalVelocity (μA t) := by
  let eps : Unit → ℝ := fun _ => ε
  let m : Unit → ℝ → Plane → ℝ := fun _ => μ
  have hcluster : ClusterVarianceDynamics.clusterVorticity eps m =
      PrescribedExteriorTagTransport.density ε μ := by
    funext t x
    simp only [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity,
      eps,m,PrescribedExteriorTagTransport.density,Fintype.sum_unique]
  obtain ⟨_,Uc,hUc,_,_,_,_,_,hCanonical,_⟩ :=
    TransportedClusterCanonicalRegularity.source_field_inputs hT.le eps hflow
      (fun _ : Unit => htransport) (fun _ : Unit => h1) (fun _ : Unit => hTop)
  have hVC := (CompactStreamVorticityC0Path.continuous_field hG).mono
    (fun p hp => ⟨hp.1,mem_univ _⟩ : Icc (0:ℝ) T ×ˢ Metric.closedBall b r ⊆ Icc (0:ℝ) T ×ˢ univ)
  obtain ⟨Uv,hUv⟩ := (isCompact_Icc.prod (isCompact_closedBall b r)).exists_bound_of_continuousOn hVC
  let U := Uc+max Uv 0
  have hU : 0≤U := add_nonneg hUc (le_max_right _ _)
  have hspeed : ∀ t∈Icc (0:ℝ) T, ∀ x∈Metric.closedBall b r, ‖u t x‖≤U := by
    intro t ht x hx
    have hk := hCanonical t ht x
    change ‖canonicalVelocity (ClusterVarianceDynamics.clusterVorticity eps m t) x‖≤Uc at hk
    rw [hcluster] at hk
    rw [hfield t ht x hx]
    exact (norm_add_le _ _).trans (add_le_add hk ((hUv (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)))
  have hidentify (s : ℝ) (hs0 : 0<s) (hsT : s≤T)
      (hcarrier : ∀ t∈Icc (0:ℝ) s, ∀ᵐ x∂(volume:Measure Plane),
        x∉Metric.closedBall b r → μ t x=0) :
      ∀ t∈Icc (0:ℝ) s, μ t=ᵐ[volume] μA t ∧ canonicalVelocity (μ t)=canonicalVelocity (μA t) := by
    have hSub : Icc (0:ℝ) s ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl hsT
    have hdom : (((volume:Measure ℝ).restrict (Icc 0 s)).prod (volume:Measure Plane)) ≤
        (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)) :=
      Measure.prod_mono (Measure.restrict_mono hSub le_rfl) le_rfl
    have hμs := hμ.mono_measure hdom
    have hactive := CommonExteriorTagIdentification.active_mem_closedBall hμs hcarrier
    have hf : ∀ᵐ p∂(((volume:Measure ℝ).restrict (Icc 0 s)).prod (volume:Measure Plane)),
        0<μ p.1 p.2 → u p.1 p.2=canonicalVelocity
          (PrescribedExteriorTagTransport.density (ε*1) μ p.1) p.2+StreamTestDerivatives.streamTest Pe p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),hactive]
        with p ht hp
      intro hn
      simpa only [mul_one] using hfield p.1 (hSub ht) p.2 (hp hn.ne')
    exact PrescribedExteriorC0TagIdentification.eq_of_candidate (ε:=ε) (Γ:=1) hs0
      (hflow.restrict hs0.le hsT) (htransport.restrict hsT) h1 hTop hc hpos hμs hK
      (fun t ht=>hsPe t (hSub ht)) (fun t ht=>hPe t (hSub ht))
      (hG.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) (hH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) hf
      (by simpa only [mul_one] using hflowA.restrict hs0.le hsT) (htransportA.restrict hsT)
      (hμA.mono_measure hdom) (by simpa only [mul_one] using hε)
  have hImprove (s : ℝ) (hs0 : 0<s) (hsT : s≤T)
      (hcarrier : ∀ t∈Icc (0:ℝ) s, ∀ᵐ x∂(volume:Measure Plane),
        x∉Metric.closedBall b r → μ t x=0) :
      ∀ᵐ x∂(volume:Measure Plane), x∉Metric.closedBall b ρ → μ s x=0 := by
    have hid := (hidentify s hs0 hsT hcarrier s ⟨hs0.le,le_rfl⟩).1
    filter_upwards [hid,hsA s ⟨hs0.le,hsT⟩] with x hx hsx
    intro hout
    exact hx.trans (hsx hout)
  have hcarrier := FixedTransportedCarrier.carrier_of_prefix_improvement hT hρ₀ hρ hU
    hflow htransport h1 hs hspeed hImprove
  exact hidentify T hT le_rfl hcarrier

end EulerLean.Patch.EntireExteriorC0TagIdentification
