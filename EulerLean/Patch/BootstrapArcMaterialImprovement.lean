import EulerLean.Patch.BootstrapArcMaterial

/-! Strict native improvements at every actual incoming arc query,
including both transition endpoints. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcMaterial
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open scoped Topology

theorem exists_native_improvements {q : ℝ} (h3 : 3 ≤ q) (r : Reference) (D : Constants)
    (href : r.valid D) :
    ∃ A ≥ (1:ℝ), ∀ (C : Constants) (B : BootstrapRegimeComparison.Constants),
      C.Tplus=D.Tplus → C.δloc=D.δloc → C.cstar=D.cstar → C.Crot=D.Crot →
      2*C.hStar ≤ 1/16 → C.δstar ≤ 1/16 → 0 < C.δarc → C.δarc ≤ 1/128 →
      4 ≤ C.c₀*C.Kout → A ≤ C.Carc →
      ∀ᶠ L : ℝ in atTop, ∀ {H t : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
        Regime C B r h H → t ∈ Icc 0 H → inStage q L N n H C.hStar C.Rout (tags h) 1 .arc t →
        ∃ ts ≤ t, positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
          let S := (t-ts)/tau q L n
          S ∈ Icc 0 C.Tplus ∧
          (∀ i, BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t)
              ≤ C.Carc ∧
            SourceEssentialSupport.essentialSupport (tags h 1 n i t) ⊆
              Metric.ball (center (tags h 1 n i t)) ((C.cstar/64)*d q L n)) ∧
          Metric.infDist (centered h 1 n t) (SourceArcSetGeometry.arcSet C.Tplus r.config) < C.δarc/2 ∧
          ∀ turn : ℕ → Circle, Matched C r h H turn →
            ‖centered h 1 n t-SourceArcCenteredReference.reference (turn n) r.orbit S‖ < C.δarc/2 := by
  obtain ⟨hpos,hext,_,_,_,_,hIn,_⟩ := href
  obtain ⟨hδloc,hδmax,_,_,hgap,_,_,hT,_⟩ := hpos
  obtain ⟨A,hA,c,_,_,Cs,_,hAll⟩ := exists_prefix_bounds (Crot:=D.Crot) h3 hT.le hgap
    hδloc hδmax.le r hext hIn
  refine ⟨A,hA,?_⟩
  intro C B ht' hl hc hr hU hδstar hδ hδarc hcone hcap
  let ξ := min (C.δarc/2) (C.cstar/64)
  have hξ : 0 < ξ := lt_min (by positivity) (by rw [hc]; positivity)
  filter_upwards [hAll C B hl hc hr hU hδstar hδarc hcone ξ hξ] with L hP
  intro H t N n hq h hg ht hstage
  have hn := hstage.2.1
  obtain ⟨ts,hts,hit⟩ := hstage.2.2.1
  have geom := hg.2.2.choose_spec.2.1
  have hS := ((geom.2.2 1 n hn.le t ht).2.2.2.2.2.1 hstage ts hit).2.1
  let S := (t-ts)/tau q L n
  have he : ts+tau q L n*S=t := by dsimp only [S]; field_simp [(tau_pos q L n).ne']; ring
  have hpre (turn : ℕ → Circle) (hm : Matched C r h H turn) :=
    hP hg hn hit hS.1 (hS.2.trans_eq ht') (he.trans_le ht.2) turn hm
  have hrow (turn : ℕ → Circle) (hm : Matched C r h H turn) := by
    have hAt := (hpre turn hm).2.2.2.2 S ⟨hS.1,le_rfl⟩
    dsimp only at hAt
    rw [he] at hAt
    exact hAt
  have hOne := hrow _ hg.2.2.choose_spec.1
  refine ⟨ts,hts,hit,hS,fun i => ⟨((hOne.1 i).1.trans hcap),?_⟩,?_,fun turn hm => ?_⟩
  · apply (hOne.1 i).2.trans
    apply Metric.ball_subset_ball
    rw [mul_comm (C.cstar/64)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (d_pos q L n).le
  · rw [ht']
    exact hOne.2.2.2.trans_le (min_le_left _ _)
  · exact (hrow turn hm).2.2.1.trans_le (min_le_left _ _)

end EulerLean.Patch.BootstrapArcMaterial
