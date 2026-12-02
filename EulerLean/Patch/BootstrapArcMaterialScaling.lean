import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.SourceNormalizedDiskRearrangement
import EulerLean.Patch.SourceProbabilityCentroidBall

/-! Physical and normalized moments of the same finite transported disk on
each closed time slice of Definition 4.1. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcMaterial
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open LogEnergyIntegrability
open scoped ENNReal
variable {q L H : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem disk_at_origin_of_time (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) :
    initial h mode n i =ᵐ[volume] fun x => DiskDensity.density (a q L n) (x-h.initialCenters mode n i) :=
  Eventually.of_forall fun x => by simp only [initial,TranslatedDiskLp.density,sub_eq_add_neg]

theorem probability_at (hg : Regime C B r h H) (mode : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 H)
    (n : ℕ) (i : Fin 4) :
    let μ := canonicalTags h mode n i t
    (∀ p : ℝ≥0∞, MemLp μ p volume) ∧ (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) ∧
      (∫ x, μ x) = 1 ∧ μ =ᵐ[volume] tags h mode n i t := by
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hf := on_unit h hg.1 mode
  have htr := (hf.2.2 n i).1
  have hi := disk_properties h mode n i
  have hp := ActiveTransportTransfer.properties_of_original_transport (hf.1.inverse_at t ht1)
    (htr t ht1) (memLp_one_iff_integrable.mp (hi.1 1)) (Eventually.of_forall hi.2.1)
  exact ⟨fun p => (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf.1 htr (hi.1 p) t ht1).1,
    hp.2.1,hp.2.2.trans hi.2.2.1,(hf.2.2 n i).2.2 t ht1⟩

theorem macro_centroid (hg : Regime C B r h H) (mode : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 H)
    {n : ℕ} (hn : n ≤ N) (i : Fin 4) :
    center (canonicalTags h mode n i t) ∈ Metric.closedBall (reference h mode t+(R L n : Plane))
      (C.δloc*R L n) := by
  obtain ⟨hp,hpos,hmass,_⟩ := probability_at hg mode ht n i
  exact (SourceProbabilityCentroidBall.centroid_mem_closedBall (hp 1) (hp ⊤) hpos hmass
    (mul_nonneg hg.2.1.1.1.le (R_pos L n).le) (BootstrapChartMaterial.macro_carrier hg mode ht hn i)).2.2

theorem scaling (hg : Regime C B r h H) (mode : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 H)
    {n : ℕ} (hn : n ≤ N) (i : Fin 4) :
    let μ := canonicalTags h mode n i t
    let dₙ := d q L n
    let ν := density dₙ 1 μ
    a q L n/dₙ = eta q L n ∧ center ν = dₙ⁻¹ • center μ ∧
      selfEnergy ν = selfEnergy μ + Real.log dₙ ∧
      deficit (eta q L n) ν = deficit (a q L n) μ ∧ 0 ≤ deficit (a q L n) μ ∧
      variance ν = (dₙ⁻¹)^2 * variance μ ∧ 0 ≤ variance μ ∧
      BootstrapPatchQuantity.moment24 ν = (dₙ⁻¹)^24 * BootstrapPatchQuantity.moment24 μ ∧
      Integrable (fun x : Plane => μ x * ‖x-center μ‖^24) volume ∧
      Integrable (fun z : Plane × Plane => logKernel (z.1-z.2)*μ z.1*μ z.2) (volume.prod volume) ∧
      ∀ rad : ℝ, (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center μ) (dₙ*rad) → μ x=0) ↔
        ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (center ν) rad → ν y=0 := by
  have hd := d_pos q L n
  have ha := a_pos q L n
  have hratio : a q L n/d q L n = eta q L n := mul_div_cancel_left₀ _ hd.ne'
  obtain ⟨hp,hpos,hmass,_⟩ := probability_at hg mode ht n i
  have hcar := BootstrapChartMaterial.macro_carrier hg mode ht hn i
  have hc := (SourceProbabilityMoments.centroid hd (hp ⊤) hcar).2.2
  obtain ⟨_,_,hv,hv0,_,hMI,_,hm,_,_⟩ := SourceProbabilityMoments.variance_and_twentyFourth hd (hp ⊤) hcar hpos
  obtain ⟨hI,_,hEnergy⟩ := SourceLogEnergyScaling.selfEnergy_dilation hd (hp 1) (hp ⊤) hcar
  have hD := (SourceLogEnergyScaling.deficit_dilation hd ha (hp 1) (hp ⊤) hmass hcar).2.2.2.2
  rw [hratio] at hD
  have hf := on_unit h hg.1 mode
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  obtain ⟨hNp,hNpos,hHeight,hNmass⟩ := SourceNormalizedDiskRearrangement.properties_at hd ha
    hf.1 (hf.2.2 n i).1 (disk_at_origin_of_time h mode n i) t ht1
  rw [hratio] at hHeight
  have hScaled := SourceProbabilityMoments.carrier hd hcar
  have hOpen : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball
      ((d q L n)⁻¹ • (reference h mode t+(R L n : Plane))) (C.δloc*R L n/d q L n+1) →
      density (d q L n) 1 (canonicalTags h mode n i t) x=0 :=
    hScaled.mono fun _ hx hOut => hx (fun hz => hOut (Metric.closedBall_subset_ball (lt_add_one _) hz))
  have hD0 := BallRearrangement.deficit_nonneg (eta_pos q L n) (hNp 1) hNpos hHeight hNmass
    (LogarithmicTaylor.ae_support_origin hOpen)
  refine ⟨hratio,hc,by simpa only [hmass,one_pow,mul_one] using hEnergy,hD,hD ▸ hD0,
    hv,hv0,hm,hMI,hI,fun rad => ⟨fun hs => ?_,fun hs => ?_⟩⟩
  · simpa only [hc,mul_div_cancel_left₀ _ hd.ne'] using SourceProbabilityMoments.carrier hd hs
  · simpa only [hc,smul_smul,mul_inv_cancel₀ hd.ne',one_smul] using
      SourcePhysicalConcentrationScaling.carrier_of_normalized hd _ rad hs

/-- Removing the four-point mean after normalizing the canonical tags gives
the exact centered configuration retained by the common regime. -/
theorem normalized_centered (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ)
    (tin s : ℝ) (ht : tin+tau q L n*s ∈ Icc (0:ℝ) 1) :
    let ν := SourceNormalizationExteriorC1.components tin (tau q L n) (d q L n) (canonicalTags h mode n)
    (fun i => ClusterCorrectedTransport.centers ν i s -
      SourceRigidResidual.mean (fun j => ClusterCorrectedTransport.centers ν j s)) =
      centered h mode n (tin+tau q L n*s) := by
  let t := tin+tau q L n*s
  have hC (i : Fin 4) : center (density (d q L n) 1 (canonicalTags h mode n i t)) =
      (d q L n)⁻¹ • center (tags h mode n i t) := by
    rw [← BootstrapFiniteSections.normalized_center h h3 mode n i ht]
    apply integral_congr_ae
    have he := ((on_unit h h3 mode).2.2 n i).2.2 t ht
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) (d_pos q L n).ne').ae_eq he]
      with x hx
    exact congrArg (fun v : ℝ => ((d q L n)^2/1*v) • x) hx
  funext i
  change center (density (d q L n) 1 (canonicalTags h mode n i t)) -
    SourceRigidResidual.mean (fun j => center (density (d q L n) 1 (canonicalTags h mode n j t))) = _
  simp only [SourceRigidResidual.mean,hC,centered,BootstrapFinitePair.centers,Vortex.centroid,
    Complex.real_smul,t]
  ring

end EulerLean.Patch.BootstrapArcMaterial
