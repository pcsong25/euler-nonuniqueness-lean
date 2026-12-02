import EulerLean.Patch.BootstrapStageMaterial
import EulerLean.Scales.BootstrapPairImpulse

/-! The entry impulse and the two neutral pair lengths used on page 37.
Ordinary outgoing times are also true arc times. The finest outgoing
state is the one balanced, rotated reference configuration at time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPairImpulseGeometry
open Set MeasureTheory Euler Vortex ConfigurationField Scales GeneralPairs
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1
variable {q L : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants} {B : BootstrapRegimeComparison.Constants}
variable {r : Reference} {h : Pair q L N hq} {H : ℝ}

theorem finest_offset (h3 : 3 ≤ q) {turn : ℕ → Circle} (hm : Matched C r h H turn) :
    offset q L N (tags h 1) 0 = 0 := by
  let b := BootstrapFinitePair.centers h 1 N 0
  let z := Vortex.centroid (b 0) (b 1) (b 2) (b 3)
  let dₙ := d q L N
  have hcen (i : Fin 4) := BootstrapFiniteSections.normalized_center h h3 1 N i (by simp : (0:ℝ) ∈ Icc 0 1)
  have he : offset q L N (tags h 1) 0 = (CenteredChart.axesCLM (centered h 1 N 0)).2 := by
    change midpointOffset _ _ _ _ = midpointOffset _ _ _ _
    simp only [hcen,centered]
    change midpointOffset (dₙ⁻¹ • b 0) (dₙ⁻¹ • b 1) (dₙ⁻¹ • b 2) (dₙ⁻¹ • b 3) =
      midpointOffset (dₙ⁻¹ • (b 0-z)) (dₙ⁻¹ • (b 1-z)) (dₙ⁻¹ • (b 2-z)) (dₙ⁻¹ • (b 3-z))
    simp only [midpointOffset,Complex.real_smul]
    ring
  rw [he,hm.1]
  change midpointOffset (rotation _ (r.config r.Ta 0)) (rotation _ (r.config r.Ta 1))
    (rotation _ (r.config r.Ta 2)) (rotation _ (r.config r.Ta 3)) = 0
  simp [Reference.config,midpointOffset,centralState_zero,centralState_one,centralState_two,centralState_three]

theorem entry_offset (hreg : Regime C B r h H) {n : ℕ} (hn : n ≤ N) {te : ℝ}
    (hout : outgoing q L N n H C.hStar C.Rout (tags h) = some te) :
    te ∈ Icc 0 H ∧ ‖offset q L n (tags h 1) te‖ ≤ 2*C.Cχ*BootstrapPairImpulse.compactSize q L n := by
  obtain ⟨h3,hv,turn,hm,hg,_⟩ := hreg
  have htime := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) hg.1.1 (tags h) (N-n)).2 te
    (by simpa only [outgoing,if_pos hn] using hout)
  refine ⟨htime,?_⟩
  rcases lt_or_eq_of_le hn with hlt | rfl
  · have ho := (ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hlt (tags h)).2
    cases hpos : positive q L N n H C.hStar C.Rout (tags h) with
    | none => simp [ho,hpos] at hout
    | some ts =>
      have hle := ((BootstrapFiniteSections.outgoing_iff h h3 hg.1 hlt hpos).mp hout).1.1
      have ha : inStage q L N n H C.hStar C.Rout (tags h) 1 .arc te :=
        ⟨rfl,hlt,⟨ts,hle,hpos⟩,fun u hu => (Option.some.inj (hout.symm.trans hu)).le⟩
      have he := ((hg.2.2 1 n hn te htime).2.2.2.2.2.1 ha ts hpos).2.2
      simpa only [BootstrapPairImpulse.compactSize,mul_assoc] using he
  · have ht := (top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) n (tags h) (t:=0) le_rfl).2.1
    have he := Option.some.inj (hout.symm.trans ht)
    rw [he,finest_offset h3 hm,norm_zero]
    have hχ : 0 < C.Cχ := hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold BootstrapPairImpulse.compactSize
    positivity [h_pos L,R_pos L n]

theorem pair_lengths (hreg : Regime C B r h H) (hδ : C.δarc ≤ 1/128)
    {n : ℕ} (hn : n ≤ N) {te t : ℝ} (hout : outgoing q L N n H C.hStar C.Rout (tags h) = some te)
    (ht : t ∈ Icc te H) :
    let b := BootstrapFinitePair.centers h 1 n t
    let dₙ := d q L n
    let ℓ := C.C₀*(C.Kout*dₙ+Gamma q L n/dₙ)
    ‖GeneralPairs.q b‖ ≤ ℓ ∧ ‖d₁ b‖ ≤ 2*dₙ ∧ ‖d₂ b‖ ≤ 2*dₙ := by
  have htime := (entry_offset hreg hn hout).1
  obtain ⟨h3,hv,turn,hm,hg,_⟩ := hreg
  have htH : t ∈ Icc 0 H := ⟨htime.1.trans ht.1,ht.2⟩
  have hpair : inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t := ⟨rfl,te,ht.1,hout⟩
  have hp := ((hg.2.2 1 n hn t htH).2.2.2.2.2.2 hpair te hout).1
  have hentry := Lemma42Definition41.entry h3 hv hδ hm hg
  have he := hentry.2 n hn te hout
  have hC : 0 < C.C₀ := hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd := d_pos q L n
  have hm₁ := mul_le_mul_of_nonneg_right hentry.1 hd.le
  have htime₁ : t-te ≤ 1 := by linarith only [htime.1,ht.2,hg.1.2]
  have htime₂ := mul_le_of_le_one_right (div_nonneg (Gamma_pos q L n).le hd.le) htime₁
  refine ⟨hp.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add_right htime₂ _) hC.le),?_,?_⟩
  · linarith only [norm_sub_norm_le (d₁ (BootstrapFinitePair.centers h 1 n t)) (d₁ (BootstrapFinitePair.centers h 1 n te)),
      hp.2.2.2.1,he.1.2,hm₁,hd]
  · linarith only [norm_sub_norm_le (d₂ (BootstrapFinitePair.centers h 1 n t)) (d₂ (BootstrapFinitePair.centers h 1 n te)),
      hp.2.2.2.2.1,he.2.2,hm₁,hd]

end EulerLean.Patch.BootstrapPairImpulseGeometry
