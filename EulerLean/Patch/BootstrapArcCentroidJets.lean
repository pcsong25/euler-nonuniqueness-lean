import EulerLean.Patch.BootstrapArcDeadline
import EulerLean.Patch.HierarchySourceArcComparisonC1

/-! Actual centered centroid jets on each available native incoming
prefix, including those shorter than the manuscript's arc deadline. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcCentroidJets
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapArcMaterial SourceNormalizationJetsC1
open scoped ENNReal Topology

def state {q L : ℝ} {N : ℕ} {hq : 1 < q} (h : Pair q L N hq) (n : ℕ) (ts s : ℝ) : Configuration :=
  centered h 1 n (time ts (tau q L n) s)

theorem eventually_jet {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (ha : C.δarc ≤ 1/128) (hk : 4 ≤ C.c₀*C.Kout) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {H ts S : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
      Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
      S ∈ Icc 0 C.Tplus → ts+tau q L n*S ≤ H → ∀ s ∈ Ioo (0:ℝ) S,
      ∃ E : Configuration, HasDerivAt (state h n ts)
        (SourceArcFieldLipschitz.centeredField (state h n ts s)+E) s ∧ ‖E‖ < ε := by
  have hT := (hv.2.2.1.trans hv.2.2.2.1).le
  have href := hv.2.2.2.2.2.2.1
  have hδloc := hv.1.1
  have hδmax := hv.1.2.1.le
  obtain ⟨A,hA,_,_,_,_,_,hprefix⟩ := exists_prefix_bounds (Crot:=C.Crot) h3 hT
    hv.1.2.2.2.2.1 hδloc hδmax r hv.2.1 href
  obtain ⟨δa,hδa,c,hc,_,D,hD,_,hcompare⟩ :=
    HierarchySourceArcComparisonC1.exists_constants hT (neg_lt_zero.mpr hv.2.1) r.orbit
      (fun t ht => (href.2.1 t ht).2.1) (fun t ht => (href.2.1 t ht).1)
  let rad := c/16
  have hr : 0 < rad := by dsimp only [rad]; positivity
  have hA0 := zero_le_one.trans hA
  obtain ⟨η₀,hη₀,_,hsmall⟩ := SupportScale.exists_threshold hA0 hr
  filter_upwards [hprefix C B rfl rfl rfl hU hδ ha hk δa hδa,
    SourceArcErrorSmall.eventually_all_small h3 hc (show 0 ≤ D by linarith only [hD])
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hA0) hε,
    eventually_scale_admissible h3, ConcentricMarginParameters.eventually_margin (half_pos hδloc) (8*rad),
    SourceEtaSmall.eventually_all_small h3 hη₀] with L hpre hρ hscale hmargin hη
  intro H ts S N n hq h hg hn hit hS hend s hs
  have hH := hg.2.2.choose_spec.2.1.1
  have ht := (at_positive hg hn hit).1
  have hτ := tau_pos q L n
  let τ := tau q L n
  let ν := SourceNormalizationExteriorC1.components ts τ (d q L n) (canonicalTags h 1 n)
  let Y := fun s i => ClusterCorrectedTransport.centers ν i s -
    SourceRigidResidual.mean (fun j => ClusterCorrectedTransport.centers ν j s)
  have hmap {u : ℝ} (hu : u ∈ Icc (0:ℝ) S) : time ts τ u ∈ Icc ts (ts+τ*S) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hu.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.2 hτ.le)⟩
  have htime {u : ℝ} (hu : u ∈ Icc (0:ℝ) S) : time ts τ u ∈ Icc 0 H :=
    ⟨ht.1.trans (hmap hu).1,(hmap hu).2.trans hend⟩
  have heq {u : ℝ} (hu : u ∈ Icc (0:ℝ) S) : Y u = state h n ts u :=
    normalized_centered h h3 1 n ts u ⟨(htime hu).1,(htime hu).2.trans hH.2⟩
  have hP := hpre hg hn hit hS.1 hS.2 hend _ hg.2.2.choose_spec.1
  have hrow := hP.2.2.2.1.1
  have hsup (u : ℝ) (hu : u ∈ Ioo (0:ℝ) S) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (ClusterCorrectedTransport.centers ν i u) rad → ν i u x=0 := by
    have huc := Ioo_subset_Icc_self hu
    have hage : time ts τ u/τ = ts/τ+u := by
      rw [time,add_div,mul_div_cancel_left₀ u (show τ ≠ 0 from hτ.ne')]
    have hclock := (hg.2.2.choose_spec.2.1.2.2 1 n hn.le _ (htime huc)).1
    have hnon := div_nonneg (htime huc).1 hτ.le
    rw [hage] at hclock hnon
    have hsize := hsmall _ (eta_pos q L n) (hη.2 n).2.1 _ hnon hclock
    filter_upwards [(hrow u huc i).2.2.2.2.2.2.1] with x hx hout
    exact hx (fun hin => hout (Metric.closedBall_subset_ball hsize hin))
  have hvar (u : ℝ) (hu : u ∈ Ioo (0:ℝ) S) : (∑ j, variance (ν j u)) ≤ 4*A*(eta q L n)^2 := by
    have he (i : Fin 4) : variance (ν i u) ≤ A*(eta q L n)^2 := by
      have hh := hrow u (Ioo_subset_Icc_self hu) i
      exact (le_add_of_nonneg_right hh.2.1).trans hh.2.2.1
    calc _ ≤ ∑ _j : Fin 4, A*(eta q L n)^2 := Finset.sum_le_sum fun i _ => he i
         _ = _ := by simp; ring
  have htube (u : ℝ) (hu : u ∈ Icc (0:ℝ) S) :
      Metric.infDist (Y u) (SourceArcSetGeometry.arcSet C.Tplus r.config) ≤ 2*δa := by
    rw [heq hu]
    exact (hP.2.2.2.2 u hu).2.2.2.le.trans (by linarith only [hδa])
  obtain ⟨_,hcar,hcen,_⟩ := history_on_prefix hg ha hk 1 hn.le ht.1 hend
  have hf := on_unit h h3 1
  have hi := disk_properties h 1
  have hm := NormalizedSourceReceiverGeometry.physical_radius_margin h3
    (L_pos_of_log_eight_le hscale.1).le hr.le hδloc hmargin n
  have hj := (hcompare 1 q L C.δloc S ts zero_lt_one h3 hscale.1 hscale.2 hδloc hδmax hS ht.1
    n N hn.le (hend.trans hH.2) _ _ _ _ hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) (canonicalTags h 1) (initial h 1)
    (fun k _ i => (hf.2.2 k i).1) (Eventually.of_forall (congrFun (initial_partition h 1)))
    (fun k _ i => (hi k i).1 1) (fun k _ i => (hi k i).1 ⊤)
    (fun k _ i => Eventually.of_forall (hi k i).2.1) (fun k _ i => (hi k i).2.2.1)
    (fun k _ i => (hi k i).2.2.2) (fun k _ i => (hf.2.2 k i).2.1)
    0 ⟨le_rfl,by positivity⟩ rad hr (by dsimp only [rad]; linarith only [hc]) hm
    (fun u => reference h 1 (time ts τ u)) (4*A) (eta q L n) (by positivity) (eta_pos q L n).le
    (fun u hu => hcar _ (hmap (Ioo_subset_Icc_self hu)))
    (fun u hu => hcen _ (hmap (Ioo_subset_Icc_self hu))) hsup hvar htube).2.1 s hs
  obtain ⟨_,hjet,hbound⟩ := hj
  change HasDerivAt Y (SourceArcFieldLipschitz.centeredField (Y s)+_) s at hjet
  rw [heq (Ioo_subset_Icc_self hs)] at hjet
  refine ⟨_,hjet.congr_of_eventuallyEq ?_,hbound.trans_lt (hρ.2 n)⟩
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  exact (heq (Ioo_subset_Icc_self hu)).symm

end EulerLean.Patch.BootstrapArcCentroidJets
