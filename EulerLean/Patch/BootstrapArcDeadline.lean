import EulerLean.Patch.BootstrapArcFirstWindow
import EulerLean.Patch.BootstrapArcMaterialImprovement

/-! The actual first outgoing hit is forced strictly inside the original
arc deadline. Only the background through the shorter tested prefix is
used. No pre-existing outgoing section is required. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcDeadline
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open SourceNormalizationJetsC1

theorem centered_radius {q L t : ℝ} {N : ℕ} {hq : 1 < q} (h : Pair q L N hq)
    (h3 : 3 ≤ q) (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    SourceSectionRadius.radius (centered h 1 n t) = shapeRadius q L n (tags h) t := by
  unfold centered
  rw [SourceSectionRadiusScaling.radius_normalized,BootstrapFiniteSections.physical_radius h h3 n ht,
    inv_mul_cancel_left₀ (sq_pos_of_pos (d_pos q L n)).ne']

theorem reference_window {C : Constants} {r : Reference} (hv : r.valid C) :
    ContinuousOn r.config (Icc (0:ℝ) C.Tplus) ∧
    StrictMonoOn (fun s => SourceSectionRadius.radius (r.config s)) (Icc 0 C.Tplus) := by
  have hi := hv.2.2.2.2.2.2.1
  constructor
  · intro t ht
    have hj := (hi.2.1 t ((neg_lt_zero.mpr hv.2.1).trans_le ht.1)).2.1
    exact (hasDerivAt_centralState (z := fun s => (r.orbit s).1)
      (w := fun s => (r.orbit s).2) (t := t) hj.fst hj.snd).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    simp only [Reference.config,SourceSectionRadius.radius_central]
    exact hi.2.2.2.2.1 hx.1 hy.1 hxy

theorem before_deadline {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (ha : C.δarc ≤ 1/128) (hk : 4 ≤ C.c₀*C.Kout) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0:ℝ), b < ε ∧ b < r.Ta ∧ r.Ta+b < C.Tplus ∧
      ∀ᶠ L : ℝ in atTop, ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
        Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
        ts+tau q L n*(r.Ta+b) ≤ H → ∀ turn : ℕ → Circle, Matched C r h H turn →
        ∃ tout ∈ Ioo ts (ts+tau q L n*(r.Ta+b)),
          outgoing q L N n H C.hStar C.Rout (tags h) = some tout ∧
          |(tout-ts)/tau q L n-r.Ta| < ε ∧
          ‖centered h 1 n tout-RotationNormalization.rotateConfiguration (turn n) (r.config r.Ta)‖ < ε := by
  have hTa := hv.2.2.1
  have hTp := hv.2.2.2.1
  obtain ⟨hc,hMono⟩ := reference_window hv
  obtain ⟨b,hb,hbε,hbTa,hbend,ξ,hξ,hwin⟩ := BootstrapArcFirstWindow.exists_window hTa hTp
    hc hMono hv.2.2.2.2.2.2.2.1 hε
  obtain ⟨_,_,_,_,_,_,_,hpre⟩ := BootstrapArcMaterial.exists_prefix_bounds (Crot:=C.Crot)
    h3 (hTa.trans hTp).le hv.1.2.2.2.2.1 hv.1.1 hv.1.2.1.le r hv.2.1 hv.2.2.2.2.2.2.1
  refine ⟨b,hb,hbε,hbTa,hbend,?_⟩
  filter_upwards [hpre C B rfl rfl rfl hU hδ ha hk ξ hξ] with L huse
  intro H ts N n hq h hg hn hit hend turn hm
  let τ := tau q L n
  let Y := fun s => centered h 1 n (time ts τ s)
  let S := r.Ta+b
  have hτ : 0 < τ := tau_pos q L n
  have hS : 0 ≤ S := add_nonneg hTa.le hb.le
  have hH := hg.2.2.choose_spec.2.1.1
  have hts := (BootstrapArcMaterial.at_positive hg hn hit).1
  have htmap {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : time ts τ s ∈ Icc 0 H :=
    ⟨add_nonneg hts.1 (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hend⟩
  have hunit : MapsTo (time ts τ) (Icc 0 S) (Icc (0:ℝ) 1) := fun _ hs => ⟨(htmap hs).1,(htmap hs).2.trans hH.2⟩
  have htime : Continuous (time ts τ) := by unfold time; fun_prop
  have hYC : ContinuousOn (fun s => SourceSectionRadius.radius (Y s)) (Icc 0 S) :=
    ((BootstrapFiniteSections.monitors_continuous h h3 n).2.comp htime.continuousOn hunit).congr
      fun s hs => centered_radius h h3 n (hunit hs)
  have hdata := huse hg hn hit hS hbend.le hend turn hm
  obtain ⟨u,hu,hR,hprevious,hclock,hstate⟩ := hwin (turn n) Y hYC
    (fun s hs => (hdata.2.2.2.2 s hs).2.2.1)
  let tout := time ts τ u
  have hu0 : 0 < u := (sub_pos.mpr hbTa).trans hu.1
  have htu := htmap (show u ∈ Icc (0:ℝ) S from ⟨hu0.le,hu.2.le⟩)
  have hinside : tout ∈ Ioo ts (ts+τ*S) :=
    ⟨lt_add_of_pos_right _ (mul_pos hτ hu0),add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hu.2 hτ)⟩
  have hnorm : (tout-ts)/τ = u := by dsimp only [tout,time]; field_simp; ring
  refine ⟨tout,hinside,?_,by rwa [hnorm],hstate⟩
  apply (BootstrapFiniteSections.outgoing_iff h h3 hH hn hit).mpr
  have hR' := (centered_radius h h3 n ⟨htu.1,htu.2.trans hH.2⟩).symm.trans hR
  refine ⟨⟨hinside.1.le,htu.2⟩,hR',?_⟩
  intro v hv' he
  let w := (v-ts)/τ
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hv'.1) hτ.le
  have hw : w < u := by
    apply (div_lt_iff₀ hτ).mpr
    have hvu : v < ts+τ*u := hv'.2
    linarith only [hvu,mul_comm τ u]
  have htw : time ts τ w = v := by dsimp only [time,w]; field_simp; ring
  apply hprevious w ⟨hw0,hw⟩
  change SourceSectionRadius.radius (centered h 1 n (time ts τ w)) = _
  rw [htw,centered_radius h h3 n ⟨hts.1.trans hv'.1,hv'.2.le.trans (htu.2.trans hH.2)⟩,he]

theorem no_arc_deadline {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (ha : C.δarc ≤ 1/128) (hk : 4 ≤ C.c₀*C.Kout) :
    ∀ᶠ L : ℝ in atTop, ∀ {H t ts : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
      Regime C B r h H → t ∈ Icc 0 H → positive q L N n H C.hStar C.Rout (tags h) = some ts →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .arc t → (t-ts)/tau q L n < C.Tplus := by
  obtain ⟨b,_,_,_,hb,hw⟩ := before_deadline h3 hv B hU hδ ha hk zero_lt_one
  filter_upwards [hw] with L hwin
  intro H t ts N n hq h hg ht hit arc
  by_contra! hLate
  have hτ := tau_pos q L n
  have h₁ := (le_div_iff₀ hτ).mp hLate
  have h₂ := mul_lt_mul_of_pos_left hb hτ
  have hshort : ts+tau q L n*(r.Ta+b) < t := by linarith only [h₁,h₂,mul_comm C.Tplus (tau q L n)]
  obtain ⟨to_,hto,hout,_⟩ := hwin hg arc.2.1 hit (hshort.le.trans ht.2) _ hg.2.2.choose_spec.1
  exact (arc.2.2.2 to_ hout).not_gt (hto.2.trans hshort)

end EulerLean.Patch.BootstrapArcDeadline
