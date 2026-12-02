import EulerLean.Patch.BootstrapStageMaterial
import EulerLean.Patch.HierarchyCentroidReferenceDriftC1
import EulerLean.Scales.OriginalMacroConfinementScale

/-! Physical centroid displacement relative to the reference through every
change of stage in the common bootstrap interval, as used on pp. 37–38. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCentroidDrift
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open OriginalMacroConfinementScale
open scoped ENNReal
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem center_zero (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ) (i : Fin 4) :
    centroid (canonicalTags h mode n i) 0 = h.initialCenters mode n i := by
  obtain ⟨hf,_,hTag⟩ := on_unit h h3 mode
  have he : canonicalTags h mode n i 0 =ᵐ[volume] initial h mode n i := by
    filter_upwards [hf.trajectories, (hTag n i).1 0 (by simp)] with x hx hval
    rwa [hx.2.1] at hval
  have he' : initial h mode n i = InitialClusterEnergy.translatedDensity (a q L n) (h.initialCenters mode n i) := by
    funext x
    simp only [initial,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
  rw [he'] at he
  exact (integral_congr_ae (he.mono fun x hx => congrArg (fun w : ℝ => w • x) hx)).trans
    (InitialClusterEnergy.center_translatedDensity (a_pos q L n) _)

theorem moves_with_reference {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    {h : Pair q L N hq} {H : ℝ} (hreg : Regime C B r h H) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*alpha q*L) (hmargin : Scales.h L/4 ≤ C.δloc)
    (hδ : C.δarc ≤ 1/128) (hcone : 4 ≤ C.c₀*C.Kout) (mode : Fin 2)
    {n : ℕ} (hn : n ≤ N) (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ‖(BootstrapFinitePair.centers h mode n t i-reference h mode t)-h.initialCenters mode n i‖ ≤
      speed q L C.cstar n*t := by
  have h3 := hreg.1
  have hkeep := hreg
  obtain ⟨_, _, _, _, hg, _⟩ := hkeep
  have hp := hg.2.1
  have hc : 0 < C.cstar := hp.2.2.2.2.1
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hg.1.2⟩
  obtain ⟨hf, hw, hTag⟩ := on_unit h h3 mode
  have h₁ := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hTop := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hprops := disk_properties h mode n i
  let b := centroid (canonicalTags h mode n i)
  let Z := reference h mode
  have hReg := CanonicalCentroidC1.centroid_c1 zero_lt_one hf hw h₁ hTop (hTag n i).1
    (memLp_one_iff_integrable.mp (hprops.1 1)) hprops.2.2.2 (hTag n i).2.1
  have hRef := TransportedCanonicalReference.bounds (q := 3) zero_lt_one (by norm_num) hf hw h₁ hTop le_rfl
  have hAC : AbsolutelyContinuousOnInterval (fun s => b s-Z s) 0 t := (hReg.2.1.sub hRef.2.2.1).mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht1.2)
  have hε (j : Fin 4) : |strength j| = 1 := by fin_cases j <;> norm_num [strength]
  have hj : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      HasDerivAt (fun u => b u-Z u) (deriv b s-canonicalVelocity ((h.evolution mode).vorticity s) (Z s)) s ∧
      ‖deriv b s-canonicalVelocity ((h.evolution mode).vorticity s) (Z s)‖ ≤ speed q L C.cstar n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1,hs.2.trans_le ht1.2⟩
    let σ := Lemma42StageGeometry.allowance C h H mode s n
    have g := (BootstrapStageMaterial.geometry hreg hδ hcone mode hsH).2
    have hσ : 0 < σ := hc.trans_le (g.lower n hn)
    have hm : Scales.h L*σ/4 ≤ C.δloc :=
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (h_pos L).le (g.upper n hn)) (by norm_num)).trans hmargin
    have hd := HierarchyCentroidReferenceDriftC1.at_time zero_lt_one h3 hL hScale hp.1.le hp.2.1.le
      hσ (g.upper n hn) hm hn strength hε i hf hw h₁ hTop (canonicalTags h mode) (initial h mode)
      (fun k _ j => (hTag k j).1) (EventuallyEq.of_eq (initial_partition h mode))
      (fun k _ j => (disk_properties h mode k j).1 1) (fun k _ j => (disk_properties h mode k j).1 ⊤)
      (fun k _ j => Eventually.of_forall (disk_properties h mode k j).2.1)
      (fun k _ j => (disk_properties h mode k j).2.2.1) hprops.2.2.2 (hTag n i).2.1 s hs1 (Z s)
      g.coarse (g.separation n hn i) (g.core n hn)
    obtain ⟨_,_,_,_,_,_,_,_,hb,hv⟩ := hd
    have hcoef : 256/σ^2+8/σ ≤ 256/C.cstar^2+8/C.cstar :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc)
        (pow_le_pow_left₀ hc.le (g.lower n hn) 2))
        (div_le_div_of_nonneg_left (by norm_num) hc (g.lower n hn))
    exact ⟨hb.differentiableAt.hasDerivAt.sub (hRef.2.2.2 s (Ioo_subset_Icc_self hs1)).1,
      hv.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoef (div_nonneg (Gamma_pos q L n).le (d_pos q L n).le)) _)⟩
  have hd := Flow.norm_sub_le_of_ac_ae_hasDerivAt ht.1 (speed_nonneg (q := q) (L := L) hc n) hAC hj
  have hb : b t = BootstrapFinitePair.centers h mode n t i :=
    integral_congr_ae (((hTag n i).2.2 t ht1).mono fun x hx => congrArg (fun w : ℝ => w • x) hx)
  have hb₀ : b 0 = h.initialCenters mode n i := center_zero h h3 mode n i
  have hZ₀ : Z 0 = 0 := hRef.2.1
  simpa only [hb,hb₀,hZ₀,sub_zero] using hd

end EulerLean.Patch.BootstrapCentroidDrift
