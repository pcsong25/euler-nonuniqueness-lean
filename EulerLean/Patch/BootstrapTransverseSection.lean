import EulerLean.Patch.BootstrapArcCoordinates
import EulerLean.Patch.BootstrapArcMaterialHistory
import EulerLean.Patch.SourceReceiverTransverseSection

/-! A native positive section selects a unique transverse outgoing section
on the tested common horizon. Its four centroids, scalar radius and
physical derivative all come from the same transported disks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapTransverseSection
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapFiniteMaterial
open BootstrapArcMaterial HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem exists_window {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (hTube : C.δarc ≤ 1/128)
    (hCone : 4 ≤ C.c₀*C.Kout) :
    ∃ T > r.Ta, ∃ b > (0:ℝ), b < r.Ta ∧ r.Ta+b < T ∧
    ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q}
      {B : BootstrapRegimeComparison.Constants} {h : Pair q L N hq},
      Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
      ts+tau q L n*T ≤ H → ∀ turn : ℕ → Circle, Matched C r h H turn →
      ∃ tout ∈ Ioo ts (ts+tau q L n*C.Tplus),
        outgoing q L N n H C.hStar C.Rout (tags h) = some tout ∧
        let τ := tau q L n
        let s := (tout-ts)/τ
        s ∈ Ioo (r.Ta-b) (r.Ta+b) ∧ |s-r.Ta| ≤ ε ∧
        ‖centered h 1 n tout-RotationNormalization.rotateConfiguration (turn n) (r.config r.Ta)‖ ≤ ε ∧
        SourceSectionRadius.radius (centers h 1 n tout) = (d q L n)^2*C.Rout ∧
        (∃ g > (0:ℝ), HasDerivAt (fun t => SourceSectionRadius.radius (centers h 1 n t)) g tout) ∧
        ∀ t ∈ Icc ts (ts+τ*(r.Ta+b)),
          SourceSectionRadius.radius (centers h 1 n t) = (d q L n)^2*C.Rout → t=tout := by
  have hRef := hv.2.2.2.2.2.2.1
  have hTa := hv.2.2.1
  have hTp := hv.2.2.2.1
  have h0 := hRef.2.1 0 (neg_lt_zero.mpr hv.2.1)
  have habs : |C.hStar| ≤ 1/16 := by rw [abs_of_pos hv.1.2.2.1]; linarith only [hU,hv.1.2.2.1]
  have hRi := hv.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl,hTa⟩
  have hRa := hv.2.2.2.2.2.2.2.1
  change SourceSectionRadius.radius (centralState _ _) < _ at hRi
  change SourceSectionRadius.radius (centralState _ _) = _ at hRa
  rw [SourceSectionRadius.radius_central] at hRi hRa
  let A := entryAllowance (2*C.Crot)
  have ha : 1 ≤ A := le_max_left _ _
  obtain ⟨Ta,_,_,huniq,T,hT,b,hb,hba,hband,δaux,_,c,_,_,D,_,_,
    η₀,_,_,Carc,_,Cm,_,Ct,_,Cs,_,huse⟩ := SourceReceiverTransverseSection.exists_accuracy h3
    (neg_lt_zero.mpr hv.2.1) ha (half_pos hv.1.2.2.2.2.1) hv.1.1 hv.1.2.1.le r.orbit
    (fun t ht => (hRef.2.1 t ht).2.1) (fun t ht => (hRef.2.1 t ht).1)
    h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.2.1 hRi habs hRef.1
  have heTa := huniq r.Ta hTa.le hRa
  subst Ta
  refine ⟨T,hT,b,hb,hba,hband,?_⟩
  intro ε hε
  let e := min ε ((C.Tplus-r.Ta)/2)
  have he : 0 < e := lt_min hε (half_pos (sub_pos.mpr hTp))
  obtain ⟨δin,hdin,L₀,_,hlarge⟩ := huse e he
  filter_upwards [eventually_ge_atTop L₀,BootstrapArcCoordinates.eventually_entry h3 C hU hδ hdin]
    with L hL hentry
  intro H ts N n hq B h hg hn hit hend turn hturn
  let τ := tau q L n
  have hτ : 0 < τ := tau_pos q L n
  have hH := hg.2.2.choose_spec.2.1.1
  obtain ⟨hts,_,_,hdata⟩ := at_positive hg hn hit
  obtain ⟨hcZ,hm,hmC,hgap⟩ := history_on_prefix hg hTube hCone 1 hn.le hts.1 hend
  have hF := on_unit h h3 1
  have hi := disk_properties h 1
  obtain ⟨_,_,_,_,_,hist⟩ := hlarge L hL
  have hh := hist (T:=1) zero_lt_one le_rfl hts.1 hn.le (hend.trans hH.2)
    hF.1 hF.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    (canonicalTags h 1) (initial h 1) (fun k _ i => (hF.2.2 k i).1)
    (Eventually.of_forall (congrFun (initial_partition h 1)))
    (fun k _ i => (hi k i).1 1) (fun k _ i => (hi k i).1 ⊤)
    (fun k _ i => Eventually.of_forall (hi k i).2.1) (fun k _ i => (hi k i).2.2.1)
    (fun k _ i => (hi k i).2.2.2) (fun k _ i => (hF.2.2 k i).2.1)
    (reference h 1) hcZ.continuousOn hm hmC (h.initialCenters 1 n) (disk_at_origin_of_time h 1 n)
    hdata.1 hdata.2.1 hdata.2.2 hgap
  obtain ⟨hbox,hξ,hw,θ,hrot,hcfg⟩ := hentry hg hn hit turn hturn
  obtain ⟨_,_,_,_,_,_,s,hs,_,_,_,_,_,hclock,hstate,hto,hroot,⟨g,hjet,hgpos⟩,hfirst,_⟩ :=
    hh _ _ _ θ _ hbox hξ hcfg hw.le
  let tout := time ts τ s
  have htH : tout ≤ H := hto.2.le.trans hend
  have ht0 : 0 < tout := hts.1.trans_lt hto.1
  have ht1 : tout < 1 := hto.2.trans_le (hend.trans hH.2)
  have heε : e ≤ ε := min_le_left _ _
  have hbuffer : e ≤ (C.Tplus-r.Ta)/2 := min_le_right _ _
  have hbefore : s < C.Tplus := by linarith only [(abs_le.mp hclock).2,hbuffer,hTp]
  have hbandTime : tout ≤ ts+τ*(r.Ta+b) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)
  have hout := BootstrapArcCoordinates.outgoing hg hn hit ⟨hto.1.le,htH⟩ hbandTime hroot hfirst
  have hsec : (tout-ts)/τ = s := by dsimp only [tout,time]; field_simp; ring
  have hY := normalized_centered h h3 1 n ts s ⟨ht0.le,ht1.le⟩
  dsimp only at hstate
  rw [hY,sub_zero,←hrot] at hstate
  refine ⟨tout,⟨hto.1,add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hbefore hτ)⟩,hout,?_⟩
  dsimp only
  rw [hsec]
  refine ⟨hs,hclock.trans heε,hstate.trans heε,?_,⟨g,hgpos,?_⟩,?_⟩
  · exact (congrArg SourceSectionRadius.radius
      (BootstrapArcCoordinates.physical_centers h h3 n ⟨ht0.le,ht1.le⟩).symm).trans hroot
  · apply hjet.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht0 ht1] with t ht
    exact congrArg SourceSectionRadius.radius
      (BootstrapArcCoordinates.physical_centers h h3 n (Ioo_subset_Icc_self ht)).symm
  · intro t ht htR
    apply hfirst t ht
    have htEnd : t ≤ ts+τ*T := ht.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hband.le hτ.le))
    exact (congrArg SourceSectionRadius.radius (BootstrapArcCoordinates.physical_centers h h3 n
      ⟨hts.1.trans ht.1,htEnd.trans (hend.trans hH.2)⟩)).trans htR

end EulerLean.Patch.BootstrapTransverseSection
