import EulerLean.Patch.BootstrapPresectionClock

/-! The original pre-entry age guard improves with a clock coefficient
selected only from the fixed event schedule and arc length. The finite sum
starts at the donor and the receiver is never used to pay for its own age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictEventClock
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41

def coefficient (Cs Tplus:ℝ):ℝ:=1+120*(Cs+Tplus)

theorem eventually_age {q:ℝ} (h3:3≤q) (C:BootstrapRegimeGeometry.Constants)
    (B:BootstrapRegimeComparison.Constants) (hCs:0≤B.Csched+C.Tplus):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te:ℝ} {r:Reference},
      Regime C B r h H → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      te/tau q L n<coefficient B.Csched C.Tplus*L*((n:ℝ)+2)^2*timeRatio q L n := by
  filter_upwards [SourceComparisonShortClock.eventually_short_clock h3 hCs zero_lt_one] with L costs
  intro N n hq h H te r hg hn hit
  let τ:=tau q L n
  let A:=B.Csched+C.Tplus
  let f:=fun j:ℕ=>tau q L j*(1+ell q L j)
  have hτ:0<τ:=tau_pos q L n
  have hl:=L_pos_of_log_eight_le costs.1
  have hs:te≤A*(∑j∈Finset.Icc (n+1) N,f j):=(BootstrapPresectionClock.schedule hg costs.1 hn hit).2.2
  have hp (j:ℕ):0≤f j:=mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg h3 costs.1 j))
  have hsum:(∑j∈Finset.Icc (n+1) N,f j)≤∑'j:ℕ,f (n+1+j):=by
    rw [show Finset.Icc (n+1) N=Finset.Ico (n+1) (N+1) by
      ext j;simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]]
    rw [Finset.sum_Ico_eq_sum_range]
    exact (costs.2.2 n).1.sum_le_tsum _ (fun j _=>hp _)
  have hrs:timeRatio q L n=Real.exp (-alpha q*L*(2*(n:ℝ)+1)):=by
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    congr 1
    ring
  have htail:=weighted_time_tail_le h3 costs.1 costs.2.1 n
  rw [tsum_div_const,←hrs] at htail
  calc
    te/τ≤(A*(∑'j:ℕ,f (n+1+j)))/τ:=div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hsum hCs)) hτ.le
    _=A*((∑'j:ℕ,f (n+1+j))/τ):=mul_div_assoc ..
    _≤A*(120*L*((n:ℝ)+2)^2*timeRatio q L n):=mul_le_mul_of_nonneg_left htail hCs
    _<coefficient B.Csched C.Tplus*L*((n:ℝ)+2)^2*timeRatio q L n:=by
      dsimp only [coefficient,A]
      have hpos:0<L*((n:ℝ)+2)^2*timeRatio q L n:=by positivity [timeRatio_pos q L n]
      linarith only [hpos]

end EulerLean.Patch.BootstrapStrictEventClock
