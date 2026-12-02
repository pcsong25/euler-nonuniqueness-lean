import EulerLean.Patch.BootstrapStrictEventClock

/-! Quantitative donor-tail price from a closed inclusive schedule, including
its strict margin at a first contact of the physical clocks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCappedEventAge
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41


theorem eventually_price {q A:ℝ} (h3:3≤q) (hA:0≤A):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {te:ℝ},te≤A*(∑j∈Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) →
    te/tau q L n<(1+120*A)*L*((n:ℝ)+2)^2*timeRatio q L n := by
  filter_upwards [SourceComparisonShortClock.eventually_short_clock h3 hA zero_lt_one] with L costs
  intro N n te hs
  let τ:=tau q L n
  let f:=fun j:ℕ=>tau q L j*(1+ell q L j)
  have hτ:0<τ:=tau_pos q L n
  have hl:=L_pos_of_log_eight_le costs.1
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
    te/τ≤(A*(∑'j:ℕ,f (n+1+j)))/τ:=div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hsum hA)) hτ.le
    _=A*((∑'j:ℕ,f (n+1+j))/τ):=mul_div_assoc ..
    _≤A*(120*L*((n:ℝ)+2)^2*timeRatio q L n):=mul_le_mul_of_nonneg_left htail hA
    _<(1+120*A)*L*((n:ℝ)+2)^2*timeRatio q L n:=by
      have hpos:0<L*((n:ℝ)+2)^2*timeRatio q L n:=by positivity [timeRatio_pos q L n]
      linarith only [hpos]

end EulerLean.Patch.BootstrapCappedEventAge
