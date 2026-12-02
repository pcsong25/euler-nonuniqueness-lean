import EulerLean.Patch.BootstrapArcMaterialEntry
import EulerLean.Patch.BootstrapChartGap

/-! Canonical flow, signed disk decomposition and same-regime geometry
for a tested incoming prefix of either native finite Euler history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcMaterial
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open scoped ENNReal
variable {q L H : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem history_on_prefix (hg : Regime C B r h H) (hδ : C.δarc ≤ 1/128)
    (hcone : 4 ≤ C.c₀*C.Kout) (mode : Fin 2) {n : ℕ} (hn : n ≤ N)
    {tin S : ℝ} (htin : 0 ≤ tin) (hend : tin+tau q L n*S ≤ H) :
    let μ := canonicalTags h mode
    let Z := reference h mode
    let t₁ := tin+tau q L n*S
    Continuous Z ∧
      (∀ t ∈ Icc tin t₁, ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z t+(R L k : Plane)) (C.δloc*R L k) → μ k i t x=0) ∧
      (∀ t ∈ Icc tin t₁, ∀ i, center (μ n i t) ∈ Metric.closedBall
        (Z t+(R L n : Plane)) (C.δloc*R L n)) ∧
      ∀ t ∈ Ioo tin t₁, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
        ∀ᵐ x ∂(volume : Measure Plane), μ k l t x ≠ 0 → ∀ j ∈ Finset.univ.erase l,
          ∀ᵐ y ∂(volume : Measure Plane), μ k j t y ≠ 0 → (C.cstar/2)*d q L k ≤ ‖x-y‖ := by
  have hf := on_unit h hg.1 mode
  have hZ := (TransportedCanonicalReference.bounds (q:=3) zero_lt_one (by norm_num)
    hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) le_rfl).1.continuous
  have htH {t : ℝ} (ht : t ∈ Icc tin (tin+tau q L n*S)) : t ∈ Icc 0 H :=
    ⟨htin.trans ht.1,ht.2.trans hend⟩
  refine ⟨hZ,fun _ ht _ hk => BootstrapChartMaterial.macro_carrier hg mode (htH ht) hk,
    fun _ ht => macro_centroid hg mode (htH ht) hn,fun _ ht _ hk => ?_⟩
  exact BootstrapChartGap.same_index_source_gap hg hδ hcone mode
    (htH ⟨ht.1.le,ht.2.le⟩) (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)))

end EulerLean.Patch.BootstrapArcMaterial
