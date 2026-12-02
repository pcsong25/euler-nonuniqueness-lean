import EulerLean.Patch.BootstrapArcMaterialScaling
import EulerLean.Patch.BootstrapInitialPatches
import EulerLean.Patch.BootstrapPositiveSection

/-! Physical initialization at the actual positive section and at the
finest outgoing section. The age is elapsed physical time from zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcMaterial
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open scoped ENNReal
variable {q L H : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

def entryAllowance (M : ℝ) : ℝ := max 1 (2*M)

def EntryBounds (q L : ℝ) (n : ℕ) (t A : ℝ) (μ : Fin 4 → ℝ → Plane → ℝ) : Prop :=
  (∀ i, variance (μ i t)+(d q L n)^2*deficit (a q L n) (μ i t) ≤ A*(a q L n)^2) ∧
  (∀ i, BootstrapPatchQuantity.moment24 (μ i t) ≤
    A*(d q L n)^24*(eta q L n*(1+t/tau q L n))^8) ∧
  ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ i t))
    (d q L n*(A*SupportScale.polynomialRadius (eta q L n) (t/tau q L n))) → μ i t x=0

private theorem of_quantity (hg : Regime C B r h H) (mode : Fin 2) {n : ℕ} (hn : n ≤ N)
    {t M : ℝ} (ht : t ∈ Icc 0 H) (hM : 0 ≤ M)
    (hP : ∀ i, BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t) ≤ M) :
    EntryBounds q L n t (entryAllowance M) (canonicalTags h mode n) := by
  have hd := d_pos q L n
  have hη := eta_pos q L n
  have hage := div_nonneg ht.1 (tau_pos q L n).le
  have hA : M ≤ entryAllowance M := (show M ≤ 2*M by linarith).trans (le_max_right _ _)
  have hEach (i : Fin 4) := by
    obtain ⟨hp,hpos,hmass,he⟩ := probability_at hg mode ht n i
    have hc := SourceEssentialSupport.isCompact_essentialSupport (hp 1).aestronglyMeasurable
      (isCompact_closedBall _ _) (BootstrapChartMaterial.macro_carrier hg mode ht hn i)
    have hnz := SourceEssentialSupport.nonempty_essentialSupport (hp 1) hpos hmass
    have hP' := (quantity_congr he hd _ _).trans_le (hP i)
    exact (BootstrapPatchQuantity.le_iff hd hη hage hc hnz).mp hP'
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have hI := (hEach i).1
    have hD := (hEach i).2.1
    rw [(scaling hg mode ht hn i).2.2.2.1] at hD
    calc
      _ ≤ M*(d q L n*eta q L n)^2+(d q L n)^2*(M*(eta q L n)^2) :=
        add_le_add hI (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
      _ = (2*M)*(a q L n)^2 := by unfold a; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · simpa only [mul_assoc] using (hEach i).2.2.1.trans (mul_le_mul_of_nonneg_right hA
      (mul_nonneg (pow_pos hd 24).le (by positivity)))
  · obtain ⟨hp,hpos,_,_⟩ := probability_at hg mode ht n i
    have hRadius : 0 ≤ SupportScale.polynomialRadius (eta q L n) (t/tau q L n) := by
      unfold SupportScale.polynomialRadius
      positivity
    have hrad := mul_le_mul_of_nonneg_right hA (mul_nonneg hd.le hRadius)
    rw [mul_left_comm (entryAllowance M)] at hrad
    filter_upwards [SourceEssentialSupport.ae_zero_outside (hp 1).aestronglyMeasurable hpos]
      with x hx hout
    exact hx fun hmem => hout (Metric.closedBall_subset_closedBall hrad ((hEach i).2.2.2 hmem))

theorem at_positive (hg : Regime C B r h H) {n : ℕ} (hn : n < N) {ts : ℝ}
    (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts) :
    ts ∈ Icc 0 H ∧ inStage q L N n H C.hStar C.Rout (tags h) 1 .chart ts ∧
      (∀ i, BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (ts/tau q L n)
        (tags h 1 n i ts) ≤ 2*C.Crot) ∧
      EntryBounds q L n ts (entryAllowance (2*C.Crot)) (canonicalTags h 1 n) := by
  have geom := hg.2.2.choose_spec.2.1
  have ht := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
    geom.1.1 (tags h) (N-n)).1 ts (by simpa only [positive,if_pos hn.le] using hit)
  have hs := BootstrapPositiveSection.chart_before hn hit le_rfl
  have hP := (geom.2.2 1 n hn.le ts ht).2.2.1 .chart hs
  have hrot := geom.2.1.2.2.2.2.2.2.2.2.1
  exact ⟨ht,hs,hP,of_quantity hg 1 hn.le ht (mul_nonneg (by norm_num) hrot.le) hP⟩

theorem top_zero (hg : Regime C B r h H) (hη : eta q L N ≤ 1) :
    outgoing q L N N H C.hStar C.Rout (tags h) = some 0 ∧
      EntryBounds q L N 0 (entryAllowance 1) (canonicalTags h 1 N) ∧
      ∀ i : Fin 4, let μ := canonicalTags h 1 N i 0
        let aₙ := a q L N
        center μ = h.initialCenters 1 N i ∧ variance μ = aₙ^2/2 ∧ deficit aₙ μ=0 ∧
          BootstrapPatchQuantity.moment24 μ=aₙ^24/13 ∧
          SourceEssentialSupport.essentialSupport μ=Metric.closedBall (h.initialCenters 1 N i) aₙ := by
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hg.2.2.choose_spec.2.1.1.1⟩
  refine ⟨(top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) N (tags h) (le_refl 0)).2.1,
    of_quantity hg 1 le_rfl h0 zero_le_one (fun i => by
      simpa only [zero_div] using (BootstrapInitialPatches.quantity h 1 N i hη)),fun i => ?_⟩
  have he := (probability_at hg 1 h0 N i).2.2.2
  have heD := he.trans (BootstrapInitialSections.tag_zero h 1 N i)
  have hc := integral_congr_ae (heD.mono fun x hx => congrArg (fun v : ℝ => v • x) hx)
  have hVD := VarianceConcentration.variance_deficit_congr heD (a q L N)
  have ha := a_pos q L N
  let hb := h.initialCenters 1 N i
  change center (canonicalTags h 1 N i 0)=center (InitialClusterEnergy.translatedDensity (a q L N) hb) at hc
  have hm : BootstrapPatchQuantity.moment24 (canonicalTags h 1 N i 0) =
      BootstrapPatchQuantity.moment24 (InitialClusterEnergy.translatedDensity (a q L N) hb) := by
    unfold BootstrapPatchQuantity.moment24
    rw [hc]
    exact integral_congr_ae (heD.mono fun x hx => congrArg (fun v : ℝ => v*‖x-
      center (InitialClusterEnergy.translatedDensity (a q L N) hb)‖^24) hx)
  exact ⟨hc.trans (InitialClusterEnergy.center_translatedDensity ha _),
    hVD.1.trans (InitialClusterEnergy.variance_translatedDensity ha _).2,
    hVD.2.trans (InitialClusterEnergy.deficit_translatedDensity _ _),
    hm.trans (TranslatedDiskInitialConcentration.moment_twenty_four ha _).2,
    (congrArg Measure.support (withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx))).trans
      (BootstrapInitialPatches.support h 1 N i)⟩

end EulerLean.Patch.BootstrapArcMaterial
