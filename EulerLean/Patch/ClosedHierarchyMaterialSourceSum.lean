import EulerLean.Patch.PreservedMiddleHierarchyMaterialNorm
import EulerLean.Patch.HierarchyMaterialFiniteSumBound
import EulerLean.Patch.TransportedHierarchyClockCost
import EulerLean.Patch.SourceProbabilityCentroidBall

/-! The closed-time material-gradient estimate (4.3) on page 30.
The enlarged canonical histories preserve the original middle fields.
All geometric hypotheses refer to the same stopped physical prefix. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ClosedHierarchyMaterialSourceSum
open Set MeasureTheory Euler TransportMoment
open TransportedHierarchyClockCost
open scoped ENNReal

/-- The carrier and component separation needed from Definition 4.1 on one prefix. -/
structure Geometry (q L H δ c : ℝ) (N n : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Z : ℝ → Plane) : Prop where
  carrier : ∀ t ∈ Icc (0 : ℝ) H, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
    y ∉ Metric.closedBall (Z t + (Scales.R L k : Plane)) (δ * Scales.R L k) → μ k j t y = 0
  pointGap : ∀ t ∈ Icc (0 : ℝ) H, ∀ P ∈ sourcePointSets, ∀ i ∈ P, ∀ j ∈ P.erase i,
    c * Scales.d q L n ≤ ‖centroid (μ n i) t - centroid (μ n j) t‖
  patchGap : ∀ t ∈ Icc (0 : ℝ) H, ∀ P ∈ sourcePointSets, ∀ i ∈ P, ∀ j ∈ Finset.univ \ P,
    ∀ᵐ y ∂(volume : Measure Plane), μ n j t y ≠ 0 → c * Scales.d q L n ≤ ‖centroid (μ n i) t - y‖
  sourceGap : ∀ t ∈ Icc (0 : ℝ) H, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
    ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 → ∀ j ∈ Finset.univ.erase l,
      ∀ᵐ z ∂(volume : Measure Plane), μ k j t z ≠ 0 → c * Scales.d q L k ≤ ‖y-z‖

/-- The supremum of the actual Jacobian norms over the two source branches
(or any family), all closed physical times and precisely the source frozen sets. -/
def materialRaw {ι : Type*} (q L H δ : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ι → ℕ → Fin 4 → ℝ → Plane → ℝ) (Z : ι → ℝ → Plane) : ℝ≥0∞ :=
  ⨆ κ, ⨆ t ∈ Icc (0 : ℝ) H, ⨆ P ∈ sourcePointSets, ⨆ i ∈ P,
    eLpNorm (PhysicalHierarchyMaterialNorm.material q L N n ε (μ κ)
      (fun j => centroid (μ κ n j) t) P i t) ⊤
      (volume.restrict (Metric.ball (Z κ t + (Scales.R L n : Plane)) (2 * δ * Scales.R L n)))

private theorem sum_nonneg (q L : ℝ) (N n : ℕ) :
    0 ≤ HierarchyMaterialFiniteSumBound.sourceSum q L N n := by
  apply Finset.sum_nonneg
  intro k _
  have hΓn := Scales.Gamma_pos q L n
  have hΓk := Scales.Gamma_pos q L k
  have hdn := Scales.d_pos q L n
  have hdk := Scales.d_pos q L k
  have hℓ := (Scales.R_pos L n).trans_le (le_max_left (Scales.R L n) (Scales.R L k))
  have hh := Scales.h_pos L
  positivity

/-- Choose one canonical extension per original bounded solution and retain its
middle transport. For every simultaneous stopped prefix, the genuine closed-time
norm obeys both inequalities of (4.3) with cutoff-independent constants. -/
theorem exists_extensions {ι : Type*} (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    (hε : ∀ j, |ε j| = 1) (Ω₀ : ι → Plane → ℝ) (μ₀ : ι → ℕ → Fin 4 → Plane → ℝ)
    (hΩ₁ : ∀ κ, MemLp (Ω₀ κ) 1 volume) (hΩTop : ∀ κ, MemLp (Ω₀ κ) ⊤ volume)
    {R : ι → ℝ} (hSupport : ∀ κ x, x ∉ Metric.closedBall (0 : Plane) (R κ) → Ω₀ κ x = 0)
    {X : (κ : ι) → ℕ → ℝ → C(CompactLabelTransport.Labels (R κ), Plane)}
    (hX : ∀ κ m, RegularizedEuler.Conclusion (Ω₀ κ) (hΩ₁ κ) m (R κ) (X κ m))
    (hPartition : ∀ κ, Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε (μ₀ κ))
    (h1 : ∀ κ k, k ≤ N → ∀ j, MemLp (μ₀ κ k j) 1 volume)
    (hTop : ∀ κ k, k ≤ N → ∀ j, MemLp (μ₀ κ k j) ⊤ volume)
    (hcs : ∀ κ k, k ≤ N → ∀ j, HasCompactSupport (μ₀ κ k j))
    (hpos : ∀ κ k, k ≤ N → ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ κ k j y)
    (hmass : ∀ κ k, k ≤ N → ∀ j, (∫ y, μ₀ κ k j y) = 1) :
    ∃ μ : ι → ℕ → Fin 4 → ℝ → Plane → ℝ,
      (∀ κ, ∃ Ω Ωanchor F G μanchor,
        Flow.IsInvertibleRegularLagrangianFlowOn 3 (fun t => canonicalVelocity (Ω t)) F G ∧
        Flow.ExactTransportOn 3 Ω Ωanchor F ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Ω (1+t) = BoundedEulerTransport.vorticity (Ω₀ κ) (R κ) (X κ) t) ∧
        PreservedMiddleFiniteHierarchy.Properties q L N ε (μ₀ κ) (BoundedEulerFlow.inverse (Ω₀ κ) (R κ) (X κ))
          Ω Ωanchor F (μ κ) μanchor) ∧
      ∀ (H δ c : ℝ) (n : ℕ) (Z : ι → ℝ → Plane), 0 ≤ H → H ≤ 1 → 3 ≤ q →
        Real.log 8 ≤ L → Real.log 2 ≤ 3 * Scales.alpha q * L → 0 < δ → δ ≤ 1/64 →
        0 < c → c ≤ 1 → n ≤ N →
        let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
        (∀ κ, Geometry q L H δ c N n (ν κ) (Z κ)) →
        let B := materialRaw q L H δ N n ε ν Z
        let S := (8192/c) * HierarchyMaterialFiniteSumBound.sourceSum q L N n
        (∀ κ t, t ∈ Icc (0 : ℝ) H → ∀ P ∈ sourcePointSets, ∀ i ∈ P,
          let b := fun j => centroid (ν κ n j) t
          let D := Metric.ball (Z κ t + (Scales.R L n : Plane)) (2 * δ * Scales.R L n)
          let field := PhysicalHierarchyMaterialNorm.material q L N n ε (ν κ) b P i t
          MemLp field ⊤ (volume.restrict D) ∧ ∀ x ∈ D,
            field x = HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => ν κ k j t) b P i x) ∧
        B ≤ ENNReal.ofReal S ∧ B < ⊤ ∧ B.toReal ≤ S ∧ S ≤ (131072/c) * Scales.h L^(2*Scales.beta q-1) := by
  classical
  choose Ω Ωanchor F G hFlow hTr _ _ _ hMiddle hFinite using fun κ =>
    PreservedMiddleHierarchyMaterialNorm.exists_history (hΩ₁ κ) (hΩTop κ) (hSupport κ) (hX κ)
  choose μ μanchor hProps hBounds using fun κ =>
    hFinite κ q L N ε (μ₀ κ) (hPartition κ) (h1 κ) (hTop κ) (hcs κ) (hpos κ) (hmass κ)
  refine ⟨μ, fun κ => ⟨Ω κ, Ωanchor κ, F κ, G κ, μanchor κ, hFlow κ, hTr κ, hMiddle κ, hProps κ⟩, ?_⟩
  intro H δ c n Z hH hH1 hq hL hScale hδ hδmax hc hc1 hnN
  dsimp only
  let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
  intro hGeometry
  let S := (8192/c) * HierarchyMaterialFiniteSumBound.sourceSum q L N n
  have hS : 0 ≤ S := mul_nonneg (div_nonneg (by norm_num) hc.le) (sum_nonneg q L N n)
  have hrad : 0 < δ * Scales.R L n := mul_pos hδ (Scales.R_pos L n)
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : 1+t ∈ Icc (0 : ℝ) 3 := by
    constructor <;> linarith only [ht.1, ht.2, hH1]
  have hcenters (κ : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (j : Fin 4) :
      centroid (ν κ n j) t ∈ Metric.closedBall (Z κ t + (Scales.R L n : Plane)) (δ * Scales.R L n) := by
    have hp := (hProps κ).2.2.2.1 (1+t) (htime t ht) n hnN j
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      hrad.le ((hGeometry κ).carrier t ht n hnN j)).2.2
  have hclosed (κ : ι) (P : Finset (Fin 4)) (hP : P ∈ sourcePointSets) := by
    have hg : Geometry q L H δ c N n (ν κ) (Z κ) := hGeometry κ
    exact hBounds κ H δ c (δ * Scales.R L n / 4) n hH hH1 hq hL hScale hδ hδmax
      hc hc1 hnN (by linarith only [hrad]) hε (Z κ) P hg.carrier (hcenters κ)
      (fun s hs => hg.pointGap s hs P hP) (fun s hs => hg.patchGap s hs P hP) hg.sourceGap
  have hRaw : materialRaw q L H δ N n ε ν Z ≤ ENNReal.ofReal S := by
    refine iSup_le fun κ => iSup_le fun t => iSup_le fun ht => iSup_le fun P => iSup_le fun hP =>
      iSup_le fun i => iSup_le fun hi => ?_
    have hg : Geometry q L H δ c N n (ν κ) (Z κ) := hGeometry κ
    have hbound := hclosed κ P hP
    have hnow := (hProps κ).2.2.2.1 (1+t) (htime t ht)
    have hcenter := Metric.closedBall_subset_closedBall (by linarith only [hrad] :
      δ * Scales.R L n ≤ 2 * δ * Scales.R L n) (hcenters κ t ht i)
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have heq := hbound.2.2.1 t ht i hi x hx
    have hrate := HierarchyMaterialFiniteSumBound.bound hq hL hScale hδ.le hδmax hc hc1
      hnN ε hε (fun k j => μ κ k j (1+t)) (fun j => centroid (ν κ n j) t) P i (Z κ t) x
      (fun k hk j => (hnow k hk j).1) (fun k hk j => (hnow k hk j).2.1)
      (fun k hk j => (hnow k hk j).2.2.1) (fun k hk j => (hnow k hk j).2.2.2)
      (hg.carrier t ht) hcenter (Metric.ball_subset_closedBall hx)
      (hg.pointGap t ht P hP i hi) (hg.patchGap t ht P hP i hi) (hg.sourceGap t ht)
    exact (congrArg norm heq).le.trans hrate.2.1
  have hsum := MaterialExteriorHierarchySums.material_rhs_sum_le hq hL hScale hnN
  have hSbound : S ≤ (131072/c) * Scales.h L^(2*Scales.beta q-1) := by
    calc
      S ≤ (8192/c) * (16 * Scales.h L^(2*Scales.beta q-1)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) hc.le)
      _ = _ := by ring
  refine ⟨?_, hRaw, hRaw.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hS), hSbound⟩
  intro κ t ht P hP i hi
  have hclosedP := hclosed κ P hP
  exact ⟨(hclosedP.1.1 t ht i hi).2.1, hclosedP.2.2.1 t ht i hi⟩

end EulerLean.Patch.ClosedHierarchyMaterialSourceSum
