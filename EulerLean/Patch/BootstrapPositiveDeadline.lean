import EulerLean.Patch.BootstrapActiveClock

/-! The active chart cannot be the first obstruction at the schedule
deadline. When the common physical interval reaches this test, the same
transported pair has a genuine first positive difference crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPositiveDeadline
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41

/-- A sufficient fixed scheduling coefficient, determined from the
entrance time, the signed weighted lower constant and the target. -/
def coefficient (hStar cw sEnt : ℝ) : ℝ :=
  1+max sEnt ((2/lambda)*(1+|Real.log (2*hStar/cw)|))

private theorem strict_duration {s hStar cw sEnt ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hent : 0 < sEnt)
    (h : sEnt ≤ s → (lambda/2)*s ≤ Real.log (2*hStar/cw)+ℓ) :
    s < coefficient hStar cw sEnt*(1+ℓ) := by
  let k := Real.log (2*hStar/cw)
  let A := (2/lambda)*(1+|k|)
  let D := max sEnt A
  have hLambda := lambda_pos
  have hratio : 0 ≤ 2/lambda := by positivity
  have h₁ : (1:ℝ) ≤ 1+ℓ := le_add_of_nonneg_right hℓ
  have hp : 0 < 1+ℓ := zero_lt_one.trans_le h₁
  have hD : 0 ≤ D := hent.le.trans (le_max_left _ _)
  have hb : s ≤ D*(1+ℓ) := by
    by_cases hs : sEnt ≤ s
    · have hdiv : s ≤ (2/lambda)*(k+ℓ) := by
        have hmul := mul_le_mul_of_nonneg_left (h hs) hratio
        rwa [←mul_assoc,show 2/lambda*(lambda/2)=1 by field_simp [hLambda.ne'],one_mul] at hmul
      have hmax : k+ℓ ≤ (1+|k|)*(1+ℓ) := by
        nlinarith only [le_abs_self k,mul_nonneg (abs_nonneg k) hℓ,abs_nonneg k]
      exact hdiv.trans <| (mul_le_mul_of_nonneg_left hmax hratio).trans <| by
        rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
    · exact (le_of_not_ge hs).trans ((le_max_left _ _).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ hD))
  change s < (1+D)*(1+ℓ)
  rw [add_mul,one_mul]
  linarith only [hb,hp]

theorem chart_before_deadline {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (hRef : 0 ≤ C.BRef) :
    ∀ᶠ L : ℝ in atTop, ∀ {H te S : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq} {r : Reference},
      Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      te+tau q L n*S ≤ H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S) →
      S < coefficient C.hStar B.cw B.sEnt*(1+ell q L n) := by
  filter_upwards [BootstrapActiveClock.eventually_log_bound h3 C B hU hδ hRef,
    eventually_ge_atTop (Real.log 8)] with L hr hL
  intro H te S N n hq h r hg hn hd hend hchart
  have hB := hg.2.2.choose_spec.2.2.1
  apply strict_duration (ell_nonneg h3 hL n) hB.2.2.2.2.2.2.2.2.1
  exact fun hs => hr hg hn hd hs hend hchart

theorem forced_section {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (hRef : 0 ≤ C.BRef)
    (hSched : coefficient C.hStar B.cw B.sEnt ≤ B.Csched) :
    ∀ᶠ L : ℝ in atTop, ∀ {H te : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq} {r : Reference},
      Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      let tlim := te+tau q L n*(B.Csched*(1+ell q L n))
      tlim ≤ H → ∃ ts ∈ Ico te tlim,
        positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
        MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
        ∀ t ∈ Ico te ts, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t≠C.hStar := by
  filter_upwards [chart_before_deadline h3 C B hU hδ hRef,eventually_ge_atTop (Real.log 8)] with L huse hL
  intro H te N n hq h r hg hn hd
  dsimp only
  let S := B.Csched*(1+ell q L n)
  intro hend
  have hprice := mul_le_mul_of_nonneg_right hSched (add_nonneg zero_le_one (ell_nonneg h3 hL n))
  have hnot : ¬inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S) := by
    intro hchart
    exact (huse hg hn hd hend hchart).not_ge hprice
  cases hit : positive q L N n H C.hStar C.Rout (tags h) with
  | none =>
    exact (hnot (Or.inr ⟨hn,fun ts he => by rw [hit] at he; contradiction⟩)).elim
  | some ts =>
    obtain ⟨ht,he,hf⟩ := (BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hd).mp hit
    have hstrict : ts < te+tau q L n*S :=
      lt_of_not_ge (fun hge => hnot (BootstrapPositiveSection.chart_before hn hit hge))
    exact ⟨ts,⟨ht.1,hstrict⟩,rfl,he,hf⟩

end EulerLean.Patch.BootstrapPositiveDeadline
