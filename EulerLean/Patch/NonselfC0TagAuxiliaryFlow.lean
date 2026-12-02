import EulerLean.Patch.NonselfCompactMatchingStreamC0
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.CanonicalHierarchyComponent
import EulerLean.Patch.PrescribedExteriorC0TagTransport
import EulerLean.Patch.CarrierFieldLocalization

/-!
# Actual auxiliary transport for an original finite-hierarchy core tag

The SAME original canonical RLF transports the total and every tag. Its
INITIAL finite partition gives the current canonical self/nonself split,
with genuine original kernel-row integrability before finite linearity.
The actual compact matching producer constructs ONE scalar for the literal
nonself field, retaining every remote tag and the three same-index companions.
An honest own-core carrier localizes its agreement in spacetime through a
measurable representative and reverse Fubini. Only then is active-label
ODE uniqueness used to construct auxiliary transport of the SAME core.

No scalar, decomposition, active-field agreement, auxiliary flow, speed,
norm, transport or temporal-jet certificate is an input. The present
stopped geometry and own-core carrier are explicit internal hypotheses;
this does not construct the common stopped regime. Source PDF pp.30--32,
78--79,86--87. K has no 1/(2*pi), and the actual epsilon_i*Gamma_n and
original physical clock are unchanged.
-/

noncomputable section
namespace EulerLean.Patch.NonselfC0TagAuxiliaryFlow
open Set Filter MeasureTheory Euler TransportMoment PrescribedPatchWeakTransport
open scoped ENNReal Topology

theorem exists_auxiliary {T L δ r s ell R : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) (hrpos : 0 < r) (hRr : R < r)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hpos : ∀ᵐ a ∂(volume : Measure Plane), 0 ≤ μ₀ n i a)
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0)
    (hCoreCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ n i) t) R → μ n i t y=0) :
    let a := ε i*Scales.Gamma q L n
    let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
    ∃ (P : ℝ × Plane → ℝ) (O : Set (ℝ × Plane)) (B : Set Plane) (Z Q : ℝ → Plane → Plane),
      Continuous P ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x))) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) ∧
      HasCompactSupport P ∧ IsCompact B ∧ (∀ t x, x ∉ B → P (t,x)=0) ∧ IsOpen O ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ n i) t) R, (t,x) ∈ O) ∧
      (∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) T → p.2 ∈ Metric.ball (centroid (μ n i) p.1) r) ∧
      (∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) T →
        StreamTestDerivatives.streamTest P p=V p ∧
        fderiv ℝ (fun x => StreamTestDerivatives.streamTest P (p.1,x)) p.2=
          fderiv ℝ (fun x => V (p.1,x)) p.2) ∧
      (∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
        μ n i p.1 p.2≠0 → canonicalVelocity (Ω p.1) p.2=
          canonicalVelocity (PrescribedExteriorTagTransport.density a (μ n i) p.1) p.2+
            StreamTestDerivatives.streamTest P p) ∧
      Flow.IsInvertibleRegularLagrangianFlowOn T
        (drift (PrescribedExteriorTagTransport.density a (μ n i)) (StreamTestDerivatives.streamTest P)) Z Q ∧
      Flow.ExactTransportOn T (μ n i) (μ₀ n i) Z ∧
      Flow.ExactTransportOn T (PrescribedExteriorTagTransport.density a (μ n i)) (a • μ₀ n i) Z ∧
      ∀ᵐ z ∂(volume : Measure Plane), μ₀ n i z≠0 → ∀ t ∈ Icc (0 : ℝ) T, X t z=Z t z := by
  dsimp only
  obtain ⟨P,O,B,hP,hPs,hDP,hDDP,hPc,hB,hBc,hO,hTube,hInside,hMatch⟩ :=
    NonselfCompactMatchingStreamC0.exists_compact_stream hT hL hδ hδmax hmargin q N n hnN i ε hr hrpos hRr
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hlocal hsep hcarrier hCompCarrier
  have hSplit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      canonicalVelocity (Ω t) x=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε i*Scales.Gamma q L n) (μ n i) t) x+
          HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t) x := by
    have hCurrent := TransportedHierarchyIdentification.canonical_at q L N ε
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop t ht x
    have he := hCurrent.2.2.2.2.trans
      (CanonicalHierarchyComponent.total_eq_component q L hnN i ε (fun k j => μ k j t) x)
    change canonicalVelocity (Ω t) x=canonicalVelocity (fun y => (ε i*Scales.Gamma q L n)*μ n i t y) x+_
    simpa only [mul_comm (Scales.Gamma q L n) (ε i)] using he
  have hMeas := (hμ n hnN i).aemeasurable
  have hSections (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ y ∂(volume : Measure Plane), μ n i t y≠0 → (t,y) ∈ O := by
    filter_upwards [hCoreCarrier t ht] with y hy
    intro ha
    have hyR : y ∈ Metric.closedBall (centroid (μ n i) t) R :=
      by_contra fun hout => ha (hy hout)
    exact hTube t ht y hyR
  have hActive : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ n i p.1 p.2≠0 → canonicalVelocity (Ω p.1) p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε i*Scales.Gamma q L n) (μ n i) p.1) p.2+
          StreamTestDerivatives.streamTest P p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      CarrierFieldLocalization.ae_mem_open_of_sections hMeas hO hSections] with p ht hp
    intro ha
    rw [hSplit p.1 ht p.2,(hMatch p (hp ha) ht).1]
  obtain ⟨Z,Q,hAux,hUnsigned,hSigned,hAgreement⟩ :=
    PrescribedExteriorC0TagTransport.exists_auxiliary hT (ε i*Scales.Gamma q L n)
      hflow (htr n hnN i) (h1 n hnN i) (hTop n hnN i) hpos hMeas
      hB (fun t _ x hx => hBc t x hx) (fun t _ => hPs t) hDDP.continuousOn hActive
  exact ⟨P,O,B,Z,Q,hP,hPs,hDP,hDDP,hPc,hB,hBc,hO,hTube,hInside,hMatch,hActive,
    hAux,hUnsigned,hSigned,hAgreement⟩

end EulerLean.Patch.NonselfC0TagAuxiliaryFlow
