import EulerLean.Patch.BootstrapArcFirstWindow
import EulerLean.Patch.BootstrapNativePairEntry

/-! Localization of an already measured outgoing root. Only the actual
query point is compared with the reference; no future tested interval
beyond the available physical section is required. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingEntryLocalization
open Set Filter MeasureTheory Euler Vortex ConfigurationField SourceSectionRadius
open RotationNormalization BootstrapSectionTimes BootstrapFinitePair BootstrapRegimeGeometry Definition41
open BootstrapStaticCompatibility BootstrapArcCentroidJets Scales SourceNormalizationJetsC1

private theorem rotation_distance (Q : Circle) (x y : Configuration) :
    ‖rotateConfiguration Q x-rotateConfiguration Q y‖ = ‖x-y‖ := by
  calc
    _ = ‖(Q:ℂ) • (x-y)‖ := by
      congr 1
      funext i
      exact ((rotation Q).map_sub (x i) (y i)).symm
    _ = ‖(Q:ℂ)‖ * ‖x-y‖ := norm_smul (Q:ℂ) (x-y)
    _ = _ := by rw [Circle.norm_coe,one_mul]

/-- Uniform in the unchanged reference rotation, an existing actual
radial root near the compact arc is near its UNIQUE reference section. -/
theorem existing_root {Z : ℝ→Configuration} {Ta T Rout ε : ℝ} (hTa : 0<Ta)
    (hT : Ta<T) (hZ : ContinuousOn Z (Icc (0:ℝ) T))
    (hMono : StrictMonoOn (fun s=>radius (Z s)) (Icc 0 T)) (hRoot : radius (Z Ta)=Rout)
    (hε : 0<ε) :
    ∃ ξ>0,∀ (Q:Circle) {s:ℝ},s∈Icc (0:ℝ) T→∀ y:Configuration,
      ‖y-rotateConfiguration Q (Z s)‖<ξ → radius y=Rout→
      |s-Ta|<ε ∧ ‖y-rotateConfiguration Q (Z Ta)‖<ε := by
  have ha : Ta∈Icc (0:ℝ) T := ⟨hTa.le,hT.le⟩
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hZ Ta ha) (ε/2) (half_pos hε)
  let b := min (min (Ta/2) ((T-Ta)/2)) (min (δ/2) (ε/2))
  have hb : 0<b := lt_min (lt_min (half_pos hTa) (half_pos (sub_pos.mpr hT)))
    (lt_min (half_pos hδ) (half_pos hε))
  have hbTa : b<Ta := ((min_le_left _ _).trans (min_le_left (Ta/2) ((T-Ta)/2))).trans_lt (half_lt_self hTa)
  have hbd : b≤(T-Ta)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hbend : Ta+b<T := by linarith only [hbd,hT]
  have hbδ : b<δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hbε : b<ε := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hleft : Ta-b∈Icc (0:ℝ) T := ⟨sub_nonneg.mpr hbTa.le,(sub_le_self _ hb.le).trans hT.le⟩
  have hright : Ta+b∈Icc (0:ℝ) T := ⟨add_nonneg hTa.le hb.le,hbend.le⟩
  let m := min (Rout-radius (Z (Ta-b))) (radius (Z (Ta+b))-Rout)
  have hm : 0<m := by
    apply lt_min
    · rw [←hRoot];exact sub_pos.mpr (hMono hleft ha (sub_lt_self _ hb))
    · rw [←hRoot];exact sub_pos.mpr (hMono ha hright (lt_add_of_pos_right _ hb))
  let K := SourceArcSetGeometry.arcSet T Z
  have hK : IsCompact K := SourceSectionRateTube.compact_arc hZ
  have hCompact : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨σ,hσ,hvalue⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous continuous_radius.continuousOn) m hm
  let ξ := min 1 (min σ (ε/2))
  refine ⟨ξ,lt_min zero_lt_one (lt_min hσ (half_pos hε)),?_⟩
  intro Q s hs y hclose hR
  obtain ⟨θ,hθ,hQ⟩ := BootstrapArcCoordinates.bounded_angle Q
  have hz : rotateConfiguration Q (Z s)∈K := ⟨s,hs,θ,hθ,by rw [hQ]⟩
  have hd : dist y (rotateConfiguration Q (Z s))<ξ := by simpa only [dist_eq_norm] using hclose
  have hY := Metric.mem_cthickening_of_dist_le _ _ 1 K hz (hd.le.trans (min_le_left _ _))
  have hh := hvalue _ hY _ (Metric.self_subset_cthickening _ hz)
    (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [Real.dist_eq,radius_rotation,hR] at hh
  have hl : Ta-b<s := lt_of_not_ge (fun h => by
    have hle := hMono.monotoneOn hs hleft h
    have hm₁ := min_le_left (Rout-radius (Z (Ta-b))) (radius (Z (Ta+b))-Rout)
    have hab := (abs_lt.mp hh).2
    linarith only [hle,hm₁,hab])
  have hr : s<Ta+b := lt_of_not_ge (fun h => by
    have hle := hMono.monotoneOn hright hs h
    have hm₂ := min_le_right (Rout-radius (Z (Ta-b))) (radius (Z (Ta+b))-Rout)
    have hab := (abs_lt.mp hh).1
    linarith only [hle,hm₂,hab])
  have hdist : |s-Ta|<b := abs_lt.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
  have hnorm := hnear hs (show dist s Ta<δ by rw [Real.dist_eq];exact hdist.trans hbδ)
  rw [dist_eq_norm] at hnorm
  have htri := norm_sub_le_norm_sub_add_norm_sub y (rotateConfiguration Q (Z s)) (rotateConfiguration Q (Z Ta))
  rw [rotation_distance] at htri
  have hnow := hclose.trans_le ((min_le_right _ _).trans (min_le_right σ (ε/2)))
  exact ⟨hdist.trans hbε,by linarith only [htri,hnow,hnorm]⟩


/-- An already measured ordinary section is quantitatively close to the
same reference section, even if the tested horizon ends at that hit. -/
theorem eventually_ordinary {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H tout:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq},
      Regime C B r h H → n<N → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∀turn:ℕ→Circle,Matched C r h H turn →
      ∃ts∈Icc (0:ℝ) tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
        |(tout-ts)/tau q L n-r.Ta|<ε ∧
        ‖centered h 1 n tout-rotateConfiguration (turn n) (r.config r.Ta)‖<ε := by
  obtain ⟨hC,hMono⟩ := BootstrapArcDeadline.reference_window hv
  obtain ⟨ξ,hξ,hLocal⟩ := existing_root hv.2.2.1 hv.2.2.2.1 hC hMono
    hv.2.2.2.2.2.2.2.1 hε
  obtain ⟨w,_,_,_,hPrefix⟩ := lemma_5_8 h3 hv B hU hδ ha hk
  filter_upwards [hPrefix ξ hξ] with L hpre
  intro H tout N n hq h hg hn hout turn hm
  obtain ⟨ts,hts,hpos,_,_,_⟩ := BootstrapDonorSections.predecessor hg hn hout
  have hArc := BootstrapNativePairEntry.outgoing_arc hg hn hout
  have htime := (BootstrapPairImpulseGeometry.entry_offset hg hn.le hout).1
  have hgGeom := hg.2.2.choose_spec.2.1
  have hArcBounds := (hgGeom.2.2 1 n hn.le tout htime).2.2.2.2.2.1 hArc ts hpos
  let S := (tout-ts)/tau q L n
  have hS : S∈Icc (0:ℝ) C.Tplus := hArcBounds.2.1
  have hTime : time ts (tau q L n) S=tout := by
    dsimp only [S,SourceNormalizationJetsC1.time]
    rw [mul_div_cancel₀ _ (tau_pos q L n).ne']
    ring
  have hEnd : ts+tau q L n*S≤H := by
    change time ts (tau q L n) S≤H
    rw [hTime];exact htime.2
  have hNow := ((hpre hg hn hpos turn hm).1 S hS hEnd S ⟨hS.1,le_rfl⟩).1
  change ‖centered h 1 n (time ts (tau q L n) S)-rotateConfiguration (turn n) (r.config S)‖<ξ at hNow
  rw [hTime] at hNow
  have hR := ((BootstrapFiniteSections.outgoing_iff h h3 hgGeom.1 hn hpos).mp hout).2.1
  have hRY : radius (centered h 1 n tout)=C.Rout := by
    rw [BootstrapArcDeadline.centered_radius h h3 n ⟨htime.1,htime.2.trans hgGeom.1.2⟩]
    exact hR
  exact ⟨ts,hts,hpos,hLocal (turn n) hS _ hNow hRY⟩

/-- The finest initialized section and every ordinary measured section
share this SAME matched reference. No future crossing is requested. -/
theorem eventually_all_entries {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H tout:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq},
      Regime C B r h H → n≤N → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∀turn:ℕ→Circle,Matched C r h H turn →
        ‖centered h 1 n tout-rotateConfiguration (turn n) (r.config r.Ta)‖<ε := by
  filter_upwards [eventually_ordinary h3 hv B hU hδ ha hk hε] with L hAll
  intro H tout N n hq h hg hn hout turn hm
  rcases lt_or_eq_of_le hn with hlt | rfl
  · obtain ⟨_,_,_,_,hc⟩ := hAll hg hlt hout turn hm
    exact hc
  · have hz := (top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      n (tags h) (t:=0) le_rfl).2.1
    have he := Option.some.inj (hout.symm.trans hz)
    rw [he,hm.1,sub_self,norm_zero]
    exact hε

end EulerLean.Patch.BootstrapOutgoingEntryLocalization
