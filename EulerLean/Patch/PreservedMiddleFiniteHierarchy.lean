import EulerLean.Euler.PreservedMiddleCanonicalTags
import EulerLean.Patch.PreservedMiddleAnchorPartition

/-!
# Actual finite signed hierarchy on one preserved-middle canonical history

The total history and its two additional total factories are chosen ONCE
before ALL finite tag queries. The supplied middle family is never changed.
Finite tag paths use those SAME maps. Their compact anchor representatives
and original-sign partition are derived from original initial data, not
supplied as a current decomposition. Genuine current norms and kernel rows
precede canonical finite-sum identification on the whole closed [0,3].

This is canonical transport outside the middle, not an Euler momentum or
endpoint off-pole/derivative theorem. Physical time is bigtime-1. There is
no geometry, crossing, phase, future support or joint-time-infinity input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PreservedMiddleFiniteHierarchy
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

/-- Transparent proved OUTPUT: actual anchors, transport, literal middle
identity, current probability and genuine original canonical rows. -/
def Properties (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    (μ₀ : ℕ → Fin 4 → Plane → ℝ) (Ymiddle : ℝ → Plane → Plane)
    (Ω : ℝ → Plane → ℝ) (Ωanchor : Plane → ℝ) (F : ℝ → Plane → Plane)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μanchor : ℕ → Fin 4 → Plane → ℝ) : Prop :=
  (∀ k ≤ N, ∀ j, MemLp (μanchor k j) 1 volume ∧ MemLp (μanchor k j) ⊤ volume ∧
    HasCompactSupport (μanchor k j) ∧ (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μanchor k j x) ∧
    (∫ x : Plane, μanchor k j x) = 1) ∧
  Ωanchor =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μanchor ∧
  (∀ k ≤ N, ∀ j, Flow.ExactTransportOn 3 (μ k j) (μanchor k j) F ∧
    AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, μ k j (1+t) = CompactLabelTransport.transported (μ₀ k j) Ymiddle t) ∧
  (∀ t ∈ Icc (0 : ℝ) 3, ∀ k ≤ N, ∀ j,
    MemLp (μ k j t) 1 volume ∧ MemLp (μ k j t) ⊤ volume ∧
    (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ k j t x) ∧ (∫ x : Plane, μ k j t x) = 1) ∧
  ∀ t ∈ Icc (0 : ℝ) 3,
    Ω t =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t) ∧
    ∀ x : Plane, Integrable (fun y : Plane => Ω t y • kernel (x-y)) volume ∧
      Integrable (fun y : Plane => HierarchyVelocitySplitting.density q L N ε
        (fun k j => μ k j t) y • kernel (x-y)) volume ∧
      (∀ k ≤ N, ∀ j, Integrable (fun y : Plane => μ k j t y • kernel (x-y)) volume) ∧
      canonicalVelocity (Ω t) x = canonicalVelocity
        (HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t)) x ∧
      canonicalVelocity (Ω t) x = HierarchyVelocitySplitting.total q L N ε (fun k j => μ k j t) x

/-- One total-history choice precedes ALL finite initial partitions/tags.
Every later finite tag choice leaves its total factories and maps fixed. -/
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
          Properties q L N ε μ₀ (BoundedEulerFlow.inverse Ω₀ R X) Ω Ωanchor F μ μanchor := by
  classical
  obtain ⟨Rt,hRt,hePlus,hPlus₁,hPlusTop,hPlusCS,RN,hRN,hsN,XN,hXN,
    RP,hRP,hsP,XP,hXP,hFlow,hTotal,hASM,hAnchor₁,hAnchorTop,hMiddle⟩ :=
    PreservedMiddleCanonicalHistory.exists_history hΩ₁ hΩTop hsΩ hX
  let Ωplus₀ := SourceInitialRearrangement.compactRepresentative
    (Metric.closedBall (0 : Plane) Rt) (BoundedEulerTransport.vorticity Ω₀ R X 1)
  let Ntotal := BoundedEulerTransport.vorticity (fun x => -Ω₀ x) RN XN
  let Mtotal := BoundedEulerTransport.vorticity Ω₀ R X
  let Ptotal := BoundedEulerTransport.vorticity Ωplus₀ RP XP
  let Ω := PreservedMiddleCanonicalHistory.vorticity Ntotal Mtotal Ptotal
  let Ωanchor := fun x => -Ntotal 1 x
  let F := PreservedMiddleCanonicalHistory.forward
    (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN)
    (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
    (BoundedEulerFlow.forward Ω₀ R X) (BoundedEulerFlow.forward Ωplus₀ RP XP)
  let G := PreservedMiddleCanonicalHistory.inverse
    (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN)
    (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
    (BoundedEulerFlow.inverse Ω₀ R X) (BoundedEulerFlow.inverse Ωplus₀ RP XP)
  refine ⟨Ω,Ωanchor,F,G,hFlow,hTotal,hASM,hAnchor₁,hAnchorTop,hMiddle,?_⟩
  intro q L N ε μ₀ hInit h1 hTop hc hpos hmass
  obtain ⟨ρ,hAnchor,hPartition⟩ := PreservedMiddleAnchorPartition.compact_anchors
    q L N ε hΩ₁ hΩTop hsN hXN μ₀ hInit h1 hTop hc hpos hmass
  let μanchor := fun k j => SourceInitialRearrangement.compactRepresentative
    (Metric.closedBall (0 : Plane) (ρ k j))
    (CompactLabelTransport.transported (μ₀ k j) (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN) 1)
  have hA (k : ℕ) (hk : k ≤ N) (j : Fin 4) : MemLp (μanchor k j) 1 volume ∧
      MemLp (μanchor k j) ⊤ volume ∧ HasCompactSupport (μanchor k j) ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μanchor k j x) ∧ (∫ x : Plane, μanchor k j x) = 1 := by
    rcases hAnchor k hk j with ⟨_,_,_,ha,hb,hc',hd,he⟩
    exact ⟨ha,hb,hc',hd,he⟩
  have hTagData (k : Fin (N+1)) (j : Fin 4) : ∃ μ : ℝ → Plane → ℝ,
      Flow.ExactTransportOn 3 μ (μanchor k j) F ∧
      AEStronglyMeasurable (Function.uncurry μ)
        (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        μ (1+t) = CompactLabelTransport.transported (μ₀ k j) (BoundedEulerFlow.inverse Ω₀ R X) t := by
    have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
    obtain ⟨Rtag,hRtag,_,_,_,_,htr,hμASM,_,hμMiddle,_⟩ :=
      PreservedMiddleCanonicalTags.properties hΩ₁ hΩTop hPlus₁ hPlusTop hsΩ hsN hsP hX hXN hXP
        (h1 k hk j) (hTop k hk j) (hc k hk j)
    have he := (hAnchor k hk j).2.2.1
    have htr' := (SourceInitialRearrangement.exactTransportOn_congr_initial he).mpr htr
    exact ⟨_,htr',hμASM,hμMiddle⟩
  choose μfinite hTrFinite hASMFinite hMidFinite using hTagData
  let μ : ℕ → Fin 4 → ℝ → Plane → ℝ := fun k j =>
    if hk : k ≤ N then μfinite ⟨k,Nat.lt_succ_of_le hk⟩ j else fun _ _ => 0
  have hTr (k : ℕ) (hk : k ≤ N) (j : Fin 4) : Flow.ExactTransportOn 3 (μ k j) (μanchor k j) F := by
    simpa only [μ,dif_pos hk] using hTrFinite ⟨k,Nat.lt_succ_of_le hk⟩ j
  have hTagASM (k : ℕ) (hk : k ≤ N) (j : Fin 4) :
      AEStronglyMeasurable (Function.uncurry (μ k j))
        (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)) := by
    simpa only [μ,dif_pos hk] using hASMFinite ⟨k,Nat.lt_succ_of_le hk⟩ j
  have hTagMiddle (k : ℕ) (hk : k ≤ N) (j : Fin 4) : ∀ t ∈ Icc (0 : ℝ) 1,
      μ k j (1+t) = CompactLabelTransport.transported (μ₀ k j) (BoundedEulerFlow.inverse Ω₀ R X) t := by
    simpa only [μ,dif_pos hk] using hMidFinite ⟨k,Nat.lt_succ_of_le hk⟩ j
  refine ⟨μ,μanchor,hA,hPartition,fun k hk j => ⟨hTr k hk j,hTagASM k hk j,hTagMiddle k hk j⟩,?_,?_⟩
  · intro t ht k hk j
    have hCur1 := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr k hk j) (hA k hk j).1 t ht).1
    have hCurTop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr k hk j) (hA k hk j).2.1 t ht).1
    have hp := ActiveTransportTransfer.properties_of_original_transport (hFlow.inverse_at t ht)
      (hTr k hk j t ht) (memLp_one_iff_integrable.mp (hA k hk j).1) (hA k hk j).2.2.2.1
    exact ⟨hCur1,hCurTop,hp.2.1,hp.2.2.trans (hA k hk j).2.2.2.2⟩
  · intro t ht
    exact ⟨TransportedHierarchyIdentification.density_ae_eq_at q L N ε hFlow hTotal μ μanchor hTr hPartition t ht,
      fun x => TransportedHierarchyIdentification.canonical_at q L N ε hFlow hTotal hAnchor₁ hAnchorTop
        μ μanchor hTr hPartition (fun k hk j => (hA k hk j).1) (fun k hk j => (hA k hk j).2.1) t ht x⟩

end EulerLean.Patch.PreservedMiddleFiniteHierarchy
