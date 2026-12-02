import EulerLean.Patch.PreservedMiddleFiniteHierarchy
import EulerLean.Patch.ClosedHierarchyReceiverMaterialNorm

/-!
# Material norm bounds on one actual preserved-middle history

The larger canonical history is chosen once, retaining the supplied middle
factory. Each original finite partition then selects its tags and compact
anchors once, before every closed-prefix geometric query. The GLOBAL tags
BigMu(1+t) give the actual endpoint derivatives. Only their values on the
closed middle slab are identified with the original middle transport.

The transparent predicates below are proved outputs: they contain literal
spatial raw norms, finiteness before toReal, and actual closed-image suprema.
Frozen indices range over P; receiving balls range over ALL FOUR centers.
No norm, derivative, larger-flow or current-partition oracle is an input.
This does not construct stopped geometry or an arbitrary later stage.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PreservedMiddleHierarchyMaterialNorm
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

/-- Literal norm conclusions, used only as an output. -/
def NormBounds (H : ℝ) (P : Finset (Fin 4))
    (F : Fin 4 → ℝ → Plane → (Plane →L[ℝ] Plane)) (D : ℝ → Set Plane) (M : ℝ) : Prop :=
  let raw := fun t => P.sup (fun i => eLpNorm (F i t) ⊤ (volume.restrict (D t)))
  let B := fun t => (raw t).toReal
  (∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P,
    AEStronglyMeasurable (F i t) (volume.restrict (D t)) ∧
    MemLp (F i t) ⊤ (volume.restrict (D t)) ∧
    eLpNorm (F i t) ⊤ (volume.restrict (D t)) ≤ ENNReal.ofReal M ∧
    eLpNorm (F i t) ⊤ (volume.restrict (D t)) < ⊤ ∧
    (eLpNorm (F i t) ⊤ (volume.restrict (D t))).toReal ≤ M) ∧
  (∀ t ∈ Icc (0 : ℝ) H, raw t ≤ ENNReal.ofReal M ∧ raw t < ⊤ ∧ 0 ≤ B t ∧ B t ≤ M) ∧
  BddAbove (B '' Icc (0 : ℝ) H) ∧ sSup (B '' Icc (0 : ℝ) H) ≤ M

/-- Both physical domains and original material identities for the SAME tags. -/
def Bounds (H q L δ c r : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Z : ℝ → Plane) (P : Finset (Fin 4)) : Prop :=
  let ν := ClosedHierarchyMaterialNorm.physicalTags μ
  let b := fun j => centroid (ν n j)
  let S := fun t => Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  let Q := SourceExteriorNormIdentification.neighborhood (2*r) b
  let F := fun i t => PhysicalHierarchyMaterialNorm.material q L N n ε ν (fun j => b j t) P i t
  let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
  NormBounds H P F S M ∧ NormBounds H P F Q M ∧
  (∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P, ∀ x ∈ S t,
    F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
      (fun k j => μ k j (1+t)) (fun j => b j t) P i x) ∧
  ∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P, ∀ j : Fin 4, ∀ x ∈ Metric.closedBall (b j t) (2*r),
    F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
      (fun k j => μ k j (1+t)) (fun j => b j t) P i x

/-- The actual history and finite tags precede ALL prefix norm queries. -/
theorem exists_history {Ω₀ : Plane → ℝ} (hΩ₁ : MemLp Ω₀ 1 volume)
    (hΩTop : MemLp Ω₀ ⊤ volume) {R : ℝ}
    (hsΩ : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → Ω₀ x = 0)
    {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion Ω₀ hΩ₁ n R (X n)) :
    ∃ (Ω : ℝ → Plane → ℝ) (Ωanchor : Plane → ℝ) (F G : ℝ → Plane → Plane),
      Flow.IsInvertibleRegularLagrangianFlowOn 3 (fun t => canonicalVelocity (Ω t)) F G ∧
      Flow.ExactTransportOn 3 Ω Ωanchor F ∧
      AEStronglyMeasurable (Function.uncurry Ω)
        (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)) ∧
      MemLp Ωanchor 1 volume ∧ MemLp Ωanchor ⊤ volume ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ω (1+t) = BoundedEulerTransport.vorticity Ω₀ R X t) ∧
      ∀ (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ),
        Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀ →
        (∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume) →
        (∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume) →
        (∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j)) →
        (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x) →
        (∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x) = 1) →
        ∃ (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μanchor : ℕ → Fin 4 → Plane → ℝ),
          PreservedMiddleFiniteHierarchy.Properties q L N ε μ₀ (BoundedEulerFlow.inverse Ω₀ R X)
            Ω Ωanchor F μ μanchor ∧
          ∀ (H δ c r : ℝ) (n : ℕ), 0 ≤ H → H ≤ 1 → 3 ≤ q → Real.log 8 ≤ L →
            Real.log 2 ≤ 3*Scales.alpha q*L → 0 < δ → δ ≤ 1/64 → 0 < c → c ≤ 1 → n ≤ N →
            2*r < δ*Scales.R L n → (∀ j, |ε j|=1) →
            ∀ (Z : ℝ → Plane) (P : Finset (Fin 4)),
            (∀ t ∈ Icc (0 : ℝ) H, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
              y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (1+t) y=0) →
            (∀ t ∈ Icc (0 : ℝ) H, ∀ j, centroid (μ n j) (1+t) ∈
              Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
            (∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P, ∀ j ∈ P.erase i,
              c*Scales.d q L n ≤ ‖centroid (μ n i) (1+t)-centroid (μ n j) (1+t)‖) →
            (∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P, ∀ j ∈ Finset.univ\P,
              ∀ᵐ y ∂(volume : Measure Plane), μ n j (1+t) y ≠ 0 →
                c*Scales.d q L n ≤ ‖centroid (μ n i) (1+t)-y‖) →
            (∀ t ∈ Icc (0 : ℝ) H, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
              ∀ᵐ y ∂(volume : Measure Plane), μ k l (1+t) y ≠ 0 →
                ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
                  μ k j (1+t) z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) →
            Bounds H q L δ c r N n ε μ Z P := by
  obtain ⟨Ω,Ωanchor,F,G,hFlow,hTr,hASM,hAnchor1,hAnchorTop,hMiddle,hFinite⟩ :=
    PreservedMiddleFiniteHierarchy.exists_history hΩ₁ hΩTop hsΩ hX
  refine ⟨Ω,Ωanchor,F,G,hFlow,hTr,hASM,hAnchor1,hAnchorTop,hMiddle,?_⟩
  intro q L N ε μ₀ hInit h1 hTop hCS hpos hmass
  obtain ⟨μ,μanchor,hProperties⟩ := hFinite q L N ε μ₀ hInit h1 hTop hCS hpos hmass
  refine ⟨μ,μanchor,hProperties,?_⟩
  intro H δ c r n hH hH1 hq hL hScale hδ hδmax hc hc1 hnN hMargin hε Z P
    hcarrier hCenters hpoint hpatch hsame
  have hCoarse := ClosedHierarchyMaterialNorm.coarse_bound hH hH1 hq hL hScale hδ hδmax hc hc1 hnN ε hε
    hFlow hTr hAnchor1 hAnchorTop μ μanchor
    (fun k hk j => (hProperties.2.2.1 k hk j).1) hProperties.2.1
    (fun k hk j => (hProperties.1 k hk j).1)
    (fun k hk j => (hProperties.1 k hk j).2.1)
    (fun k hk j => (hProperties.1 k hk j).2.2.2.1)
    (fun k hk j => (hProperties.1 k hk j).2.2.2.2)
    (fun k hk j => (hProperties.1 k hk j).2.2.1)
    (fun k hk j => (hProperties.2.2.1 k hk j).2.1)
    Z hcarrier hCenters P hpoint hpatch hsame
  have hReceiver := ClosedHierarchyReceiverMaterialNorm.receiver_bound hH hH1 hq hL hScale hδ hδmax hc hc1
    hnN hMargin ε hε hFlow hTr hAnchor1 hAnchorTop μ μanchor
    (fun k hk j => (hProperties.2.2.1 k hk j).1) hProperties.2.1
    (fun k hk j => (hProperties.1 k hk j).1)
    (fun k hk j => (hProperties.1 k hk j).2.1)
    (fun k hk j => (hProperties.1 k hk j).2.2.2.1)
    (fun k hk j => (hProperties.1 k hk j).2.2.2.2)
    (fun k hk j => (hProperties.1 k hk j).2.2.1)
    (fun k hk j => (hProperties.2.2.1 k hk j).2.1)
    Z hcarrier hCenters P hpoint hpatch hsame
  exact ⟨⟨fun t ht i hi => (hCoarse.1 t ht i hi).2,hCoarse.2⟩,
    ⟨fun t ht i hi => (hReceiver.1 t ht i hi).2,hReceiver.2⟩,
    fun t ht i hi => (hCoarse.1 t ht i hi).1,
    fun t ht i hi => (hReceiver.1 t ht i hi).1⟩

end EulerLean.Patch.PreservedMiddleHierarchyMaterialNorm
