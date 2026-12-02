import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.ActualReceiverCenteredPaths

/-! Before a receiver's positive crossing, all larger configurations
are still in their original charts. Their physical and normalized
centroid rows use the phases from the same stopped comparison. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserCharts
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal

private theorem previous {q L H hStar Rout T : ℝ} {N j : ℕ} {μ : Tags}
    (hj : j+1<N) (hc : inStage q L N (j+1) H hStar Rout μ 1 .chart T) :
    inStage q L N j H hStar Rout μ 1 .chart T := by
  have hj' : j<N := by omega
  have hcurrent := (hc.resolve_left (by decide)).2
  refine Or.inr ⟨hj',?_⟩
  intro ts hit
  rw [(ordinary_sections hj' μ).1] at hit
  cases he : outgoing q L N (j+1) H hStar Rout μ with
  | none => rw [he] at hit; cases hit
  | some te =>
    rw [he,Option.bind_some] at hit
    rw [(ordinary_sections hj μ).2] at he
    cases hs : positive q L N (j+1) H hStar Rout μ with
    | none => rw [hs] at he; cases he
    | some tp =>
      rw [hs,Option.bind_some] at he
      exact ((hcurrent tp hs).trans (first_mem he).1).trans (first_mem hit).1

theorem charts_on_prefix {q L H hStar Rout T u : ℝ} {N n : ℕ} {μ : Tags}
    (hc : inStage q L N n H hStar Rout μ 1 .chart T)
    {j : ℕ} (hj : j≤n) (hu : u≤T) (mode : Fin 2) :
    inStage q L N j H hStar Rout μ mode .chart u := by
  have hcoarse : inStage q L N j H hStar Rout μ 1 .chart T := by
    induction n generalizing j with
    | zero =>
      have : j=0 := by omega
      subst j; exact hc
    | succ k ih =>
      rcases eq_or_lt_of_le hj with he | hl
      · simpa only [he] using hc
      · exact ih (previous ((hc.resolve_left (by decide)).1) hc) (Nat.le_of_lt_succ hl)
  fin_cases mode
  · exact Or.inl rfl
  · obtain ⟨hlt,hbefore⟩ := hcoarse.resolve_left (by decide)
    exact Or.inr ⟨hlt,fun t ht=>hu.trans (hbefore t ht)⟩

theorem chart_rows {q L H T : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16)
    (hTH : T≤H) (hc : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T)
    {Φ : Phases n} (hΦ : PhaseData h n Φ T) (j : Fin (n+1)) :
    ActualReceiverCenteredPaths.ChartRows q L T j (tags h) (Φ j) := by
  have hn := (hc.resolve_left (by decide)).1
  have hj : (j:ℕ)≤n := Nat.le_of_lt_succ j.isLt
  have geo := hg.2.2.choose_spec.2.1
  intro t ht mode
  have htime : t∈Icc (0:ℝ) H := ⟨ht.1,ht.2.trans hTH⟩
  have hunit : t∈Icc (0:ℝ) 1 := ⟨ht.1,htime.2.trans geo.1.2⟩
  have hchart := ((geo.2.2 mode j (hj.trans hn.le) t htime).2.2.2.2.1
    (charts_on_prefix hc hj ht.2 mode)).1
  obtain ⟨_,_,_,hUb,hVb,hAb,hχ⟩ := hchart
  refine ⟨?_,?_,hχ.trans hδ,(hΦ j mode).2.2 t ht⟩
  · intro i
    let e := h.evolution mode
    have h₁ := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
    have hTop := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
    have hs := TaggedMomentContinuity.disk_tag_carrier hg.1 e h₁ hTop le_rfl le_rfl
      (tag_transport h mode j i) t hunit
    have hm : MemLp (tags h mode j i t) ⊤ volume :=
      (TranslatedDiskLp.memLp _ _ ⊤).comp_measurePreserving
        (e.regularLagrangianFlow.inverse_at t hunit).inverse_measurePreserving
    exact SourceProbabilityMoments.centroid (d_pos q L j) hm hs
  · let γ := axes q L j (tags h mode) t
    change (Intrinsic.A γ.1.1 γ.1.2, ActualSaddle.U γ.1.1 γ.1.2,
      ActualSaddle.V γ.1.1 γ.1.2) ∈ smallSaddleBox
    change |Intrinsic.A γ.1.1 γ.1.2-1|≤C.δstar at hAb
    change |ActualSaddle.U γ.1.1 γ.1.2|≤2*C.hStar at hUb
    change |ActualSaddle.V γ.1.1 γ.1.2|≤C.δstar at hVb
    refine ⟨?_,?_,?_⟩
    · obtain ⟨h₁,h₂⟩ := abs_le.mp (hAb.trans hδ)
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
    · simpa only [mem_Icc,neg_div] using abs_le.mp (hUb.trans hU)
    · simpa only [mem_Icc,neg_div] using abs_le.mp (hVb.trans hδ)

end EulerLean.Patch.BootstrapCoarserCharts
