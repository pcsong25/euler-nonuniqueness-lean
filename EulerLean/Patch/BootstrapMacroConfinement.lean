import EulerLean.Patch.BootstrapCentroidDrift
import EulerLean.Patch.BootstrapReferenceSpeed

/-! The enclosing disks in Proposition 4.5 for both original finite
histories. Changing between the chart and outgoing pair changes the
admissible core radius. The speed integration starts at physical time
zero and the final scale is uniform over all the stage changes. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMacroConfinement
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open OriginalMacroConfinementScale
open scoped Topology ENNReal

theorem initial_offset {q L B ψ : ℝ} {N : ℕ} {hq : 1 < q} {h : Pair q L N hq}
    {v : VortexState} (hp : Prepared h B v ψ)
    (hw : ∀ k : ℕ, B*ReferenceBox.width q L k < 1/16)
    (mode : Fin 2) {n : ℕ} (hn : n ≤ N) (i : Fin 4) :
    ‖h.initialCenters mode n i-(R L n : Plane)‖ ≤ max 2 ‖centralState v.1 v.2‖*d q L n := by
  obtain ⟨p, hp⟩ := hp
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  obtain ⟨hQ,hT⟩ := hp j i
  have hu : |p.val j| ≤ 1/16 := (p.property j).trans (hw n).le
  have hh := (CenteredGeometry.source_box_geometry 1 (p.val j) 0 0 0
    (by norm_num) hu (by norm_num) (by norm_num)).2.1 i
  have hquiet : ‖QuietHierarchyEulerParameterFamily.centers q L B p (j,i)-(R L n : Plane)‖ ≤
      max 2 ‖centralState v.1 v.2‖*d q L n := by
    simp only [QuietHierarchyEulerParameterFamily.centers, j, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (d_pos q L n).le]
    exact (mul_le_mul_of_nonneg_left (hh.trans (le_max_left 2 _)) (d_pos q L n).le).trans_eq (mul_comm _ _)
  fin_cases mode
  · change ‖h.initialCenters (0 : Fin 2) n i-(R L n : Plane)‖ ≤ _
    rw [show h.initialCenters 0 n i = _ from hQ]
    exact hquiet
  · change ‖h.initialCenters (1 : Fin 2) n i-(R L n : Plane)‖ ≤ _
    rw [show h.initialCenters 1 n i = _ from hT]
    by_cases hn' : n=N
    · subst N
      simp [TriggeredHierarchyInitialData.centers,j,Real.norm_of_nonneg (d_pos q L n).le]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (le_max_right 2 ‖centralState v.1 v.2‖))
        (d_pos q L n).le).trans_eq (mul_comm _ _)
    · simpa only [TriggeredHierarchyInitialData.centers, show (j : ℕ) ≠ N from hn', if_false] using hquiet

theorem eventually_all_cutoffs {q : ℝ} (hq : 3 ≤ q) {C : Constants} {r : Reference}
    (hv : r.valid C) (hδ : C.δarc ≤ 1/128) (hcone : 4 ≤ C.c₀*C.Kout) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {H ψ : ℝ}
      {B : BootstrapRegimeComparison.Constants}, Regime C B r h H → Prepared h C.BRef v ψ →
      ∀ (mode : Fin 2) {t : ℝ}, t ∈ Icc (0 : ℝ) H →
        ‖deriv (reference h mode) t‖ ≤ 32*(Scales.h L)^beta q ∧
        ∀ n ≤ N, ∀ i : Fin 4, SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆
          Metric.ball (reference h mode t+(R L n : Plane)) (C.δloc*R L n/2) := by
  have hloc := hv.1.1
  have hc := hv.1.2.2.2.2.1
  have hB := hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc1 : C.cstar ≤ 1 := (BootstrapStageMaterial.static hv hcone).compactGap.trans (by norm_num)
  have hh : Tendsto Scales.h atTop (𝓝 (0 : ℝ)) := Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_paid hq hc hc1 (half_pos hloc) v, ReferenceBox.eventually_all_small hq hB.le
    (show (0 : ℝ) < 1/16 by norm_num), hh.eventually (gt_mem_nhds (half_pos hloc))] with L hPay hWidth hSmall
  obtain ⟨hL,hScale,_,hStart,hFinal⟩ := hPay
  intro N hq₀ h H ψ B hreg hp mode t ht
  have hr := hreg
  obtain ⟨_,_,_,_,hg,_⟩ := hr
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hg.1.2⟩
  refine ⟨(BootstrapReferenceSpeed.in_all_stages hreg hL hScale mode ht).2.2, ?_⟩
  intro n hn i x hx
  let b := BootstrapFinitePair.centers h mode n t i
  let Z := reference h mode t
  let g := (BootstrapStageMaterial.geometry hreg hδ hcone mode ht).1
  let σ := Lemma42StageGeometry.allowance C h H mode t n
  have hd := d_pos q L n
  have hR := R_pos L n
  have hm : MemLp (tags h mode n i t) 1 volume := ((disk_properties h mode n i).1 1).comp_measurePreserving
    (((h.evolution mode).regularLagrangianFlow.inverse_at t ht1).inverse_measurePreserving)
  have hcore : ‖x-b‖ ≤ σ*d q L n/32 := by
    simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp (SourceEssentialSupport.support_subset_closed
      hm.aestronglyMeasurable Metric.isClosed_closedBall (g.core n hn i) hx) : dist x b ≤ σ*d q L n/32)
  have hdn := NonselfCentroidBallSpatial.d_le_h_mul_radius hq hWidth.1.le n
  have hCoreSmall := mul_le_of_le_one_left hd.le (g.upper n hn)
  have hWidthSmall := mul_lt_mul_of_pos_right hSmall hR
  have hMove := BootstrapCentroidDrift.moves_with_reference hreg hL hScale (by linarith only [hSmall,hloc])
    hδ hcone mode hn i ht
  have hStartDist := initial_offset hp hWidth.2 mode hn i
  have hCenter : ‖b-(Z+(R L n : Plane))‖ ≤ speed q L C.cstar n*t+max 2 ‖centralState v.1 v.2‖*d q L n := by
    rw [show b-(Z+(R L n : Plane)) = ((b-Z)-h.initialCenters mode n i)+(h.initialCenters mode n i-(R L n : Plane)) by abel]
    exact (norm_add_le _ _).trans (add_le_add hMove hStartDist)
  have hTime := mul_le_of_le_one_right (speed_nonneg (q:=q) (L:=L) hc n) ht1.2
  have hall := (norm_sub_le_norm_sub_add_norm_sub x b (Z+(R L n : Plane))).trans (add_le_add hcore hCenter)
  have hpay := hFinal n
  have hstart := hStart n
  rw [Metric.mem_ball,dist_eq_norm]
  change ‖x-(Z+(R L n : Plane))‖ < _
  change σ*d q L n ≤ d q L n at hCoreSmall
  nlinarith only [hall,hTime,hpay,hstart,hCoreSmall,hdn,hWidthSmall,
    mul_pos hc hd,mul_pos hloc hR,a_pos q L n]

end EulerLean.Patch.BootstrapMacroConfinement
