import EulerLean.Euler.ConstructedCanonicalTagData
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Patch.TransportedHierarchyIdentification

/-!
# The actual auxiliary anchor retains the original signed partition

The negative total factory is fixed before any tag. Initial finite AE
partition data pull back through its SAME actual inverse. Negating the
total endpoint cancels the negated initial signs, while unsigned tags
are unchanged. Genuine current L1/Top and probability data precede
explicit compact representatives and the finite AE representative
intersection. The cutoff is inclusive and all four tags are retained.

No auxiliary partition, tag transport/current certificate, suffix choice,
new flow, phase, outside Euler law or endpoint regularity is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PreservedMiddleAnchorPartition
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem density_neg_signs (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → Plane → ℝ) :
    HierarchyVelocitySplitting.density q L N (fun j => -ε j) μ =
      fun x => -HierarchyVelocitySplitting.density q L N ε μ x := by
  funext x
  simp only [HierarchyVelocitySplitting.density,mul_neg,neg_mul,Finset.sum_neg_distrib]

/-- Existing initial-partition transport, with the actual negative
factory, derives the ORIGINAL signs at the reflected auxiliary anchor. -/
theorem negative_factory_at (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    {Ω₀ : Plane → ℝ} (hΩ₁ : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {RN : ℝ} (hsN : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) RN → -Ω₀ x = 0)
    {XN : ℕ → ℝ → C(CompactLabelTransport.Labels RN, Plane)}
    (hXN : ∀ n, RegularizedEuler.Conclusion (fun x => -Ω₀ x) hΩ₁.neg n RN (XN n))
    (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀) :
    (fun x => -BoundedEulerTransport.vorticity (fun y => -Ω₀ y) RN XN 1 x) =ᵐ[volume]
      HierarchyVelocitySplitting.density q L N ε (fun k j =>
        CompactLabelTransport.transported (μ₀ k j)
          (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN) 1) := by
  have hFlow := ConstructedCanonicalTagData.canonicalFlow hΩ₁.neg hΩTop.neg hsN hXN
  have hTotal := BoundedEulerTransport.exactTransport hΩ₁.neg hΩTop.neg hsN hXN
  have hTag (k : ℕ) (_ : k ≤ N) (j : Fin 4) :
      Flow.ExactTransportOn 1
        (CompactLabelTransport.transported (μ₀ k j)
          (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN))
        (μ₀ k j) (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN) :=
    CompactLabelTransport.exactTransport hFlow.inverse_at
  have hInitNeg : (fun x => -Ω₀ x) =ᵐ[volume]
      HierarchyVelocitySplitting.density q L N (fun j => -ε j) μ₀ := by
    filter_upwards [hInit] with x hx
    rw [hx]
    exact (congrFun (density_neg_signs q L N ε μ₀) x).symm
  have hEnd := TransportedHierarchyIdentification.density_ae_eq_at q L N (fun j => -ε j)
    hFlow hTotal (fun k j => CompactLabelTransport.transported (μ₀ k j)
      (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)) μ₀ hTag hInitNeg 1 (by norm_num)
  filter_upwards [hEnd] with x hx
  change BoundedEulerTransport.vorticity (fun y => -Ω₀ y) RN XN 1 x = _ at hx
  rw [hx,congrFun (density_neg_signs q L N ε _) x,neg_neg]

/-- Initial data alone derive compact probability representatives of ALL
finite anchor tags and their genuine original-sign partition. -/
theorem compact_anchors (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    {Ω₀ : Plane → ℝ} (hΩ₁ : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {RN : ℝ} (hsN : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) RN → -Ω₀ x = 0)
    {XN : ℕ → ℝ → C(CompactLabelTransport.Labels RN, Plane)}
    (hXN : ∀ n, RegularizedEuler.Conclusion (fun x => -Ω₀ x) hΩ₁.neg n RN (XN n))
    (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x) = 1) :
    let ν := fun k j => CompactLabelTransport.transported (μ₀ k j)
      (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN) 1
    ∃ ρ : ℕ → Fin 4 → ℝ,
      let μanchor := fun k j => Patch.SourceInitialRearrangement.compactRepresentative
        (Metric.closedBall (0 : Plane) (ρ k j)) (ν k j)
      (∀ k ≤ N, ∀ j, 0 < ρ k j ∧
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) (ρ k j) → ν k j x = 0) ∧
        μanchor k j =ᵐ[volume] ν k j ∧ MemLp (μanchor k j) 1 volume ∧
        MemLp (μanchor k j) ⊤ volume ∧ HasCompactSupport (μanchor k j) ∧
        (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μanchor k j x) ∧ (∫ x : Plane, μanchor k j x) = 1) ∧
      (fun x => -BoundedEulerTransport.vorticity (fun y => -Ω₀ y) RN XN 1 x) =ᵐ[volume]
        HierarchyVelocitySplitting.density q L N ε μanchor := by
  classical
  let ν := fun k j => CompactLabelTransport.transported (μ₀ k j)
    (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN) 1
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hData (k : Fin (N+1)) (j : Fin 4) : ∃ Ra > 0,
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) Ra → ν k j x = 0) ∧
      let f := Patch.SourceInitialRearrangement.compactRepresentative (Metric.closedBall (0 : Plane) Ra) (ν k j)
      f =ᵐ[volume] ν k j ∧ MemLp f 1 volume ∧ MemLp f ⊤ volume ∧ HasCompactSupport f ∧
        (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ f x) ∧ (∫ x : Plane, f x) = 1 := by
    have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
    obtain ⟨hF,_,_,_,htr,_,_,_,Ra,hRa,hs,hRep⟩ :=
      ConstructedCanonicalTagData.properties hΩ₁.neg hΩTop.neg hsN hXN
        (h1 k hk j) (hTop k hk j) (hc k hk j)
    have hR := hRep 1 ht1
    have hp := ActiveTransportTransfer.properties_of_original_transport (hF.inverse_at 1 ht1)
      (htr 1 ht1) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
    refine ⟨Ra,hRa,hs 1 ht1,hR.1,hR.2.1,hR.2.2.1,hR.2.2.2,?_,?_⟩
    · filter_upwards [hR.1,hp.2.1] with x hx hpx
      change Patch.SourceInitialRearrangement.compactRepresentative
        (Metric.closedBall (0 : Plane) Ra) (ν k j) x=ν k j x at hx
      change 0 ≤ ν k j x at hpx
      rw [hx]
      exact hpx
    · exact (integral_congr_ae hR.1).trans (hp.2.2.trans (hmass k hk j))
  choose Ra hRa hRep using hData
  let ρ : ℕ → Fin 4 → ℝ := fun k j => if hk : k ≤ N then Ra ⟨k,Nat.lt_succ_of_le hk⟩ j else 1
  let μanchor := fun k j => Patch.SourceInitialRearrangement.compactRepresentative
    (Metric.closedBall (0 : Plane) (ρ k j)) (ν k j)
  have hAll (k : ℕ) (hk : k ≤ N) (j : Fin 4) : 0 < ρ k j ∧
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) (ρ k j) → ν k j x = 0) ∧
      μanchor k j =ᵐ[volume] ν k j ∧ MemLp (μanchor k j) 1 volume ∧ MemLp (μanchor k j) ⊤ volume ∧
      HasCompactSupport (μanchor k j) ∧ (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μanchor k j x) ∧
      (∫ x : Plane, μanchor k j x) = 1 := by
    simpa only [ρ,dif_pos hk,μanchor] using
      And.intro (hRa ⟨k,Nat.lt_succ_of_le hk⟩ j) (hRep ⟨k,Nat.lt_succ_of_le hk⟩ j)
  refine ⟨ρ,hAll,?_⟩
  have he : ∀ᵐ x ∂(volume : Measure Plane), ∀ k ∈ Finset.range (N+1), ∀ j : Fin 4,
      μanchor k j x=ν k j x :=
    (eventually_all_finset _).mpr (fun k hk => eventually_all.mpr (fun j =>
      (hAll k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j).2.2.1))
  filter_upwards [negative_factory_at q L N ε hΩ₁ hΩTop hsN hXN μ₀ hInit,he] with x hx hxe
  refine hx.trans ?_
  dsimp only [HierarchyVelocitySplitting.density]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j _
  change Scales.Gamma q L k*ε j*ν k j x=Scales.Gamma q L k*ε j*μanchor k j x
  rw [hxe k hk j]

end EulerLean.Patch.PreservedMiddleAnchorPartition
