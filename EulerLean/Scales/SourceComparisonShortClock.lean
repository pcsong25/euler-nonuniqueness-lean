import EulerLean.Scales.ChooseL

/-!
# One uniform short source clock at every geometrically larger index

Source PDF pp.22--23, (3.5), and the finite schedule used in (6.14).
The existing genuine weighted-time tail is normalized by the ORIGINAL
physical tau_k. A single polynomial-exponential bound, independent of k,
turns its 120*L*(k+2)^2*exp(-alpha*L*(2k+1)) majorant into
480*B*L*exp(-alpha*L) once alpha*L>=1. Actual positive-exponent decay
then gives ONE eventual L threshold before ALL indices and cutoffs.

True unnormalized-tail summability is derived before dividing its actual
tsum by tau_k. The original log8/log2 admissibility margins are retained.
For k<n, every nonnegative finite inclusive schedule n..N is genuinely
bounded by that same complete tail; an empty schedule is also covered.
Thus any honest physical T bounded by the supplied schedule has
T/tau_k<epsilon. No crossing, phase, reset age, desired time bound,
hierarchy flow, comparison result or relative-forcing law is assumed.
The downstream application can set epsilon to its already chosen positive
source3.4 horizon, and intersect this threshold with other one-L margins.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.SourceComparisonShortClock
open Set Filter
open scoped Topology

private theorem tail_le {q L B : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hSep : Real.log 2≤3*alpha q*L) (haL : 1≤alpha q*L)
    (hB : ∀ k : ℕ, ((k : ℝ)+1)^2*Real.exp (-(k : ℝ))≤B) (k : ℕ) :
    (∑' j : ℕ, tau q L (k+1+j)*(1+ell q L (k+1+j)))/tau q L k≤
      480*B*L*Real.exp (-alpha q*L) := by
  have hLpos : 0<L := L_pos_of_log_eight_le hL
  have hk : 0≤(k : ℝ) := Nat.cast_nonneg k
  have hkk : (k : ℝ)≤2*(k : ℝ) := by
    simpa only [two_mul] using (le_add_of_nonneg_right hk : (k : ℝ)≤(k : ℝ)+(k : ℝ))
  have hk2 : (k : ℝ)+2≤2*((k : ℝ)+1) := by
    calc
      _≤2*(k : ℝ)+2 := add_le_add hkk le_rfl
      _=_ := by rw [mul_add,mul_one]
  have hPoly : ((k : ℝ)+2)^2≤4*((k : ℝ)+1)^2 := by
    simpa only [mul_pow,show (2 : ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (by positivity) hk2 2
  have hm : (k : ℝ)≤(alpha q*L)*(k : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right haL hk
  have hm2 : (k : ℝ)≤(alpha q*L)*(2*(k : ℝ)) :=
    hm.trans (mul_le_mul_of_nonneg_left hkk (zero_le_one.trans haL))
  have hExp : Real.exp (-alpha q*L*(2*(k : ℝ)+1))≤
      Real.exp (-(k : ℝ))*Real.exp (-alpha q*L) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _=-((alpha q*L)*(2*(k : ℝ)))+(-alpha q*L) := by
        simp only [neg_mul,mul_add,mul_one]
      _≤-(k : ℝ)+(-alpha q*L) := add_le_add (neg_le_neg hm2) le_rfl
  have hPolyExp : ((k : ℝ)+2)^2*Real.exp (-alpha q*L*(2*(k : ℝ)+1))≤
      4*B*Real.exp (-alpha q*L) := by
    calc
      _≤(4*((k : ℝ)+1)^2)*(Real.exp (-(k : ℝ))*Real.exp (-alpha q*L)) :=
        mul_le_mul hPoly hExp (Real.exp_pos _).le (by positivity)
      _=4*(((k : ℝ)+1)^2*Real.exp (-(k : ℝ)))*Real.exp (-alpha q*L) := by ac_rfl
      _≤_ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB k) (by norm_num)) (Real.exp_pos _).le
  have hTail := weighted_time_tail_le hq hL hSep k
  rw [tsum_div_const] at hTail
  calc
    _≤120*L*((k : ℝ)+2)^2*Real.exp (-alpha q*L*(2*(k : ℝ)+1)) := hTail
    _=120*L*(((k : ℝ)+2)^2*Real.exp (-alpha q*L*(2*(k : ℝ)+1))) := mul_assoc _ _ _
    _≤120*L*(4*B*Real.exp (-alpha q*L)) :=
      mul_le_mul_of_nonneg_left hPolyExp (by positivity : 0≤120*L)
    _=(120*4)*B*L*Real.exp (-alpha q*L) := by ac_rfl
    _=_ := by norm_num

theorem eventually_short_clock {q Csched ε : ℝ} (hq : 3≤q) (hC : 0≤Csched) (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      ∀ k : ℕ, Summable (fun j : ℕ => tau q L (k+1+j)*(1+ell q L (k+1+j))) ∧
        Csched*(∑' j : ℕ, tau q L (k+1+j)*(1+ell q L (k+1+j)))/tau q L k<ε := by
  obtain ⟨B,_hB,hBound⟩ := exists_polynomial_exp_bound 2
  have ha := alpha_pos hq
  have hLimit : Tendsto (fun L : ℝ => (480*B*Csched)*L*Real.exp (-alpha q*L)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (alpha q) ha).const_mul
      (480*B*Csched)
    simpa only [Real.rpow_one,mul_assoc,mul_zero] using hh
  have hSmall := hLimit.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_scale_admissible hq,eventually_ge_atTop (1/alpha q),hSmall]
    with L hAd hLarge hSmall
  have haL : 1≤alpha q*L := by
    simpa only [mul_comm L] using (div_le_iff₀ ha).mp hLarge
  refine ⟨hAd.1,hAd.2,?_⟩
  intro k
  have hSum : Summable (fun j : ℕ => tau q L (k+1+j)*(1+ell q L (k+1+j))) :=
    (summable_div_const_iff (tau_pos q L k).ne').mp (summable_weighted_time_tail hq hAd.1 hAd.2 k)
  refine ⟨hSum,?_⟩
  calc
    _=Csched*((∑' j : ℕ, tau q L (k+1+j)*(1+ell q L (k+1+j)))/tau q L k) := by ring
    _≤Csched*(480*B*L*Real.exp (-alpha q*L)) :=
      mul_le_mul_of_nonneg_left (tail_le hq hAd.1 hAd.2 haL hBound k) hC
    _=(480*B*Csched)*L*Real.exp (-alpha q*L) := by ring
    _<ε := hSmall

theorem eventually_finite_schedule {q Csched ε : ℝ} (hq : 3≤q) (hC : 0≤Csched) (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      ∀ k n N : ℕ, k<n → ∀ T : ℝ, 0≤T →
        T≤Csched*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) → T/tau q L k<ε := by
  filter_upwards [eventually_short_clock hq hC hε] with L hClock
  refine ⟨hClock.1,hClock.2.1,?_⟩
  intro k n N hkn T _hT hSchedule
  have hNonneg (j : ℕ) : 0≤tau q L j*(1+ell q L j) :=
    mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg hq hClock.1 j))
  have hSubset : Finset.Icc n N⊆Finset.Icc (k+1) N :=
    Finset.Icc_subset_Icc (Nat.succ_le_iff.mpr hkn) le_rfl
  have hFinite : (∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j))≤
      ∑' j : ℕ,tau q L (k+1+j)*(1+ell q L (k+1+j)) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun j _ _ => hNonneg j)).trans
    have hIntervals : Finset.Icc (k+1) N=Finset.Ico (k+1) (N+1) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
    rw [hIntervals,Finset.sum_Ico_eq_sum_range]
    exact (hClock.2.2 k).1.sum_le_tsum _ (fun j _ => hNonneg _)
  exact (div_le_div_of_nonneg_right (hSchedule.trans
    (mul_le_mul_of_nonneg_left hFinite hC)) (tau_pos q L k).le).trans_lt (hClock.2.2 k).2

end EulerLean.Scales.SourceComparisonShortClock
