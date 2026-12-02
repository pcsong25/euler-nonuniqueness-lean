import EulerLean.Patch.NonselfVelocityC1
import EulerLean.Foundation.MaterialJetUncurrying

/-!
# Actual joint C1 of EVERY original nonself spatial velocity jet

Source PDF pp.31--32, the qualitative prerequisite for (4.5).
The same original initial data, canonical RLF, transported tags and
honest stopped geometry derive ALL genuine spatial orders including
ZERO. At zero, primary zero-currying applies to the already-derived
ORIGINAL velocity C1. At each successor, the original gradient-jet
producer and a fixed primary uncurrying isometry give the actual
velocity jet C1. No new base/time jet, assigned tensor, field estimate,
clock change, higher temporal smoothness or main theorem is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NonselfVelocityJetsC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem all_orders {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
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
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    let S := PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
    let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
    ContDiffOn ℝ 1 V S ∧
      (∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) ((Prod.mk t) ⁻¹' S)) ∧
      ∀ ν : ℕ, ContDiffOn ℝ 1
        (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2) S := by
  let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
  have hV := NonselfVelocityC1.velocity_c1 hT hL hδ hδmax hmargin q N n hnN i ε hr
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier
  refine ⟨hV.1,hV.2,?_⟩
  intro ν
  cases ν with
  | zero =>
    have he : (fun p : ℝ × Plane => iteratedFDeriv ℝ 0 (fun x => V (p.1,x)) p.2)=
        (continuousMultilinearCurryFin0 ℝ Plane Plane).symm ∘ V := by
      funext p
      exact congrFun (iteratedFDeriv_zero_eq_comp (𝕜 := ℝ) (f := fun x => V (p.1,x))) p.2
    rw [he]
    exact (continuousMultilinearCurryFin0 ℝ Plane Plane).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hV.1
  | succ m =>
    have hG := NonselfGradientMixedDerivatives.c1_material hT hL hδ hδmax hmargin q N n hnN i ε hr
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier m
    exact MaterialJetUncurrying.contDiffOn_jet V m hG.1

end EulerLean.Patch.NonselfVelocityJetsC1
