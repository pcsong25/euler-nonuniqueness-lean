import EulerLean.Patch.BootstrapInitialSections
import EulerLean.Patch.BootstrapMacroConfinement

/-! The literal initial material disks in both finite histories supply
the full patch quantity and strict enclosing-disk margins at physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialPatches
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapInitialSections BootstrapRegimeGeometry
open scoped ENNReal
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem support (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) :
    SourceEssentialSupport.essentialSupport (tags h mode n i 0) =
      Metric.closedBall (h.initialCenters mode n i) (a q L n) := by
  have he : tags h mode n i 0 =ᵐ[volume] TranslatedDiskLp.density (a q L n) (h.initialCenters mode n i) := by
    filter_upwards [tag_zero h mode n i] with x hx
    simpa only [TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using hx
  exact (congrArg Measure.support (withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx))).trans
    (TransportedDiskSupport.essentialSupport_disk (a_pos q L n) _)

theorem quantity (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) (hη : eta q L n ≤ 1) :
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) 0 (tags h mode n i 0) ≤ 1 := by
  let b := h.initialCenters mode n i
  let η := eta q L n
  let dₙ := d q L n
  have hd := d_pos q L n
  have ha := a_pos q L n
  have he := tag_zero h mode n i
  have hS := support h mode n i
  have hb : center (tags h mode n i 0)=b := congrFun (centers_zero h mode n) i
  have hD := congrFun (SourceNormalizedDiskRearrangement.density_translated_disk hd ha b)
  have hDil : CanonicalSpatialRescaling.density dₙ 1 (tags h mode n i 0) =ᵐ[volume]
      InitialClusterEnergy.translatedDensity η (dₙ⁻¹ • b) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae_eq he] with x hx
    change dₙ^2/1*tags h mode n i 0 (dₙ • x)=_
    change tags h mode n i 0 (dₙ • x) = InitialClusterEnergy.translatedDensity (a q L n) b (dₙ • x) at hx
    rw [hx]
    simpa only [CanonicalSpatialRescaling.density,InitialClusterEnergy.translatedDensity,a,
      mul_div_cancel_left₀ _ hd.ne',dₙ,η,b] using hD x
  have hDef := (VarianceConcentration.variance_deficit_congr hDil η).2
  have hVar := (VarianceConcentration.variance_deficit_congr he η).1
  have hMom : BootstrapPatchQuantity.moment24 (tags h mode n i 0) = (a q L n)^24/13 := by
    unfold BootstrapPatchQuantity.moment24
    rw [hb,←InitialClusterEnergy.center_translatedDensity ha b]
    exact (integral_congr_ae (he.mono fun x hx => congrArg (fun z : ℝ =>
      z * ‖x-center (InitialClusterEnergy.translatedDensity (a q L n) b)‖^24) hx)).trans
      (TranslatedDiskInitialConcentration.moment_twenty_four ha b).2
  apply (BootstrapPatchQuantity.le_iff hd (eta_pos q L n) (le_refl (0:ℝ))
    (hS ▸ isCompact_closedBall _ _) (hS ▸ Metric.nonempty_closedBall.mpr ha.le)).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [hVar,(InitialClusterEnergy.variance_translatedDensity ha _).2,a,one_mul]
    linarith [sq_nonneg (dₙ*η)]
  · rw [hDef,InitialClusterEnergy.deficit_translatedDensity]
    positivity
  · rw [hMom,a,mul_pow]
    simp only [one_mul,add_zero,mul_one]
    have hp := pow_le_pow_of_le_one (eta_pos q L n).le hη (by norm_num : (8:ℕ)≤24)
    linarith only [mul_le_mul_of_nonneg_left hp (pow_pos hd 24).le,
      mul_nonneg (pow_pos hd 24).le (pow_pos (eta_pos q L n) 8).le]
  · rw [hS,hb,one_mul,a]
    apply Metric.closedBall_subset_closedBall
    exact mul_le_mul_of_nonneg_left (SupportComparisonBarrier.core_le_polynomialRadius (eta_pos q L n) hη le_rfl) hd.le

theorem reference_zero (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) : reference h mode 0 = 0 := by
  obtain ⟨hf,hw,_⟩ := on_unit h h3 mode
  exact (TransportedCanonicalReference.bounds (q:=3) zero_lt_one (by norm_num) hf hw
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) le_rfl).2.1

theorem eventually_macro {q B δ : ℝ} (h3 : 3 ≤ q) (hB : 0 ≤ B) (hδ : 0 < δ) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {ψ : ℝ}, Prepared h B v ψ →
      ∀ mode (n : ℕ), n ≤ N → ∀ i : Fin 4, SourceEssentialSupport.essentialSupport (tags h mode n i 0) ⊆
        Metric.ball (reference h mode 0+(R L n : Plane)) (δ*R L n) := by
  obtain ⟨A,_,_,hm⟩ := TriggeredInitialCarrierParameters.exists_threshold h3 hδ v 0
  filter_upwards [eventually_ge_atTop A,ReferenceBox.eventually_all_small h3 hB (show (0:ℝ)<1/16 by norm_num)] with L hL hw
  intro N hq₀ h ψ hp mode n hn i
  rw [support,reference_zero h h3 mode,zero_add]
  intro x hx
  have hc := BootstrapMacroConfinement.initial_offset hp hw.2 mode hn i
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  rw [Metric.mem_ball,dist_eq_norm]
  exact ((norm_sub_le_norm_sub_add_norm_sub x (h.initialCenters mode n i) (R L n : Plane)).trans
    ((add_le_add hx hc).trans (hm L hL n))).trans_lt (half_lt_self (mul_pos hδ (R_pos L n)))

end EulerLean.Patch.BootstrapInitialPatches
