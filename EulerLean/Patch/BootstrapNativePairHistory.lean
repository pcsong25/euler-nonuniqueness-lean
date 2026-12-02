import EulerLean.Patch.BootstrapOrderedPairParameters
import EulerLean.Patch.BootstrapChartGap

/-! Full original prehistory for a given native outgoing test. Every
stage, including each already activated other index, supplies the raw
point/support clearances. The original canonical maps are only restricted,
never restarted or replaced by a second finite Euler solution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativePairHistory
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open scoped ENNReal Topology
variable {q L H : ℝ} {N : ℕ} {hq : 1<q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

/-- Genuine flow and all tag transports from physical time zero on a
smaller tested original horizon. Joint measurability restricts as well. -/
theorem transport (hg : Regime C B r h H) {T : ℝ} (hT : 0≤T) (hTH : T≤H) :
    let Ω := (h.evolution 1).vorticity
    let F := CanonicalRegularFlow.forward Ω
    let Y := CanonicalRegularFlow.inverse Ω
    Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) F Y ∧
    Flow.ExactTransportOn T Ω (SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1)) F ∧
    ∀ k i, Flow.ExactTransportOn T (canonicalTags h 1 k i) (initial h 1 k i) F ∧
      AEStronglyMeasurable (Function.uncurry (canonicalTags h 1 k i))
        (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)) := by
  have hT1 := hTH.trans hg.2.2.choose_spec.2.1.1.2
  have hu := on_unit h hg.1 1
  exact ⟨hu.1.restrict hT hT1,hu.2.1.restrict hT1,
    fun k i => ⟨(hu.2.2 k i).1.restrict hT1,
      IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hu.2.2 k i).2.1 hT1⟩⟩

/-- All original-time macro, point, core, point-to-patch and patch-to-patch
rows of the pair factory, with the fixed static clearance. -/
theorem geometry (hg : Regime C B r h H) (hcs : C.cstar=1/8)
    (hδ : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout) {T : ℝ} (hT : 0<T) (hTH : T≤H) :
    let μ := canonicalTags h 1
    let Z := TransportedCanonicalReference.reference T (h.evolution 1).vorticity
    ∀ t ∈ Icc (0:ℝ) T, ∀ k≤N,
      (∀ i,∀ᵐ y∂(volume:Measure Plane),
        y∉Metric.closedBall (Z t+(R L k:Plane)) (C.δloc*R L k)→μ k i t y=0) ∧
      (∀ i j:Fin 4,i≠j→(1/8:ℝ)*d q L k≤‖centroid (μ k i) t-centroid (μ k j) t‖) ∧
      (∀ i,∀ᵐ y∂(volume:Measure Plane),
        y∉Metric.closedBall (centroid (μ k i) t) (3*d q L k/128)→μ k i t y=0) ∧
      (∀ i j:Fin 4,i≠j→∀ᵐ y∂(volume:Measure Plane),
        μ k j t y≠0→(1/16:ℝ)*d q L k≤‖centroid (μ k i) t-y‖) ∧
      ∀ i:Fin 4,∀ᵐ y∂(volume:Measure Plane),μ k i t y≠0→
        ∀ j∈Finset.univ.erase i,∀ᵐ z∂(volume:Measure Plane),μ k j t z≠0→
          (1/16:ℝ)*d q L k≤‖y-z‖ := by
  dsimp only
  intro t ht k hk
  have htH : t∈Icc (0:ℝ) H := ⟨ht.1,ht.2.trans hTH⟩
  have hG := (BootstrapStageMaterial.geometry hg hδ hcone 1 htH).2
  let σ := Lemma42StageGeometry.allowance C h H 1 t
  have hlow : (1/8:ℝ)≤σ k := by simpa only [hcs] using hG.lower k hk
  have hup : σ k≤3/4 := by
    dsimp only [σ,Lemma42StageGeometry.allowance]
    split <;> norm_num [hcs]
  have hd := d_pos q L k
  have hlowd := mul_le_mul_of_nonneg_right hlow hd.le
  have hsep (i j:Fin 4) (hij:i≠j) : σ k*d q L k≤‖centroid (canonicalTags h 1 k i) t-centroid (canonicalTags h 1 k j) t‖ :=
    hG.separation k hk i j (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  refine ⟨?_,fun i j hij => hlowd.trans (hsep i j hij),?_,?_,?_⟩
  · intro i
    rw [reference_on_prefix h hg.1 1 hT (hTH.trans hg.2.2.choose_spec.2.1.1.2) t ht]
    exact hG.coarse k hk i
  · intro i
    filter_upwards [hG.core k hk i] with y hy hout
    exact hy (fun hmem => hout (Metric.closedBall_subset_closedBall (by
      have hh:=mul_le_mul_of_nonneg_right hup hd.le
      linarith only [hh]) hmem))
  · intro i j hij
    filter_upwards [hG.core k hk j] with y hy hny
    have hyBall := Classical.byContradiction (fun hout => hny (hy hout))
    rw [Metric.mem_closedBall,dist_eq_norm] at hyBall
    have htri := norm_sub_le_norm_sub_add_norm_sub (centroid (canonicalTags h 1 k i) t) y
      (centroid (canonicalTags h 1 k j) t)
    linarith only [htri,hyBall,hsep i j hij,hlowd,hd]
  · intro i
    simpa only [hcs,show (1/8:ℝ)/2=1/16 by norm_num] using BootstrapChartGap.same_index_source_gap hg hδ hcone 1 htH hk i

end EulerLean.Patch.BootstrapNativePairHistory
