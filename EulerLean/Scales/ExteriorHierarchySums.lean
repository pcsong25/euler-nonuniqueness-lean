import EulerLean.Scales.Margins

/-!
# Gaussian scale sums for exterior spatial derivatives

Source: PDF pages 30--31, the absolute-mass sums in (4.1) and the sharper
Hessian estimate (4.2). All radii and circulations below are the original
fixed hierarchy from (3.1). Geometric domination proves summability before
any infinite sum is compared. The reversed finite sum retains the last
coarser radius, and the exact Gaussian ratio then bounds the inner Hessian
contribution by that same radius.

The two final estimates retain ALL coarser sources and an arbitrary finite
number of finer sources. Their constants are independent of that cutoff,
the observed index and L under the stated scale margins. They are scalar
mass sums; no exterior velocity, common bootstrap regime, kernel derivative
estimate or space-time smoothness of a transported patch is assumed or
concluded here. The four component contributions can subsequently be
summed after their actual support separation has been proved.
-/

noncomputable section
namespace EulerLean.Scales.ExteriorHierarchySums
open Filter
open scoped Topology

variable {L r q : ℝ}

theorem radius_power_eq_exp (L : ℝ) (n : ℕ) (r : ℝ) :
    R L n ^ r = Real.exp (-L * (n : ℝ)^2 * r) := by
  rw [R, ← Real.exp_mul]

theorem radius_power_add_le_geometric (hL : 0 ≤ L) (hr : 0 ≤ r) (m j : ℕ) :
    R L (m+j)^r ≤ R L m^r * Real.exp (-L*r)^j := by
  rw [radius_power_eq_exp, radius_power_eq_exp,
    ← Real.rpow_natCast (Real.exp (-L*r)) j, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := sq_add_sub_sq_ge m j
  nlinarith [mul_nonneg (mul_nonneg hL hr) (sub_nonneg.mpr hs)]

theorem radius_power_tail (hL : 0 ≤ L) (hr : 0 < r)
    (hdecay : Real.log 2 ≤ L*r) (m : ℕ) :
    Summable (fun j : ℕ => R L (m+j)^r) ∧
      (∑'j : ℕ, R L (m+j)^r) ≤ 2 * R L m^r := by
  have he : Real.exp (-L*r) ≤ (1/2:ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1/2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hgeom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (R L m^r)
  have hbound (j : ℕ) : R L (m+j)^r ≤ R L m^r * (1/2:ℝ)^j :=
    (radius_power_add_le_geometric hL hr.le m j).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le he j) (Real.rpow_pos_of_pos (R_pos L m) _).le)
  have hs : Summable (fun j : ℕ => R L (m+j)^r) :=
    Summable.of_nonneg_of_le (fun j => (Real.rpow_pos_of_pos (R_pos L (m+j)) _).le)
      hbound hgeom
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑'j : ℕ, R L m^r * (1/2:ℝ)^j := hs.tsum_le_tsum hbound hgeom
    _ = 2 * R L m^r := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)]; ring

theorem inverse_radius_power_sum (hL : 0 ≤ L) (hr : 0 < r)
    (hdecay : Real.log 2 ≤ L*r) (n : ℕ) :
    (∑k ∈ Finset.range (n+1), R L k^(-r)) ≤ 2 * R L n^(-r) := by
  have hstep (n : ℕ) : R L n^(-r) ≤ (1/2:ℝ) * R L (n+1)^(-r) := by
    have hh : (1/2:ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [radius_power_eq_exp,radius_power_eq_exp,hh,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg (mul_nonneg hL hr.le) hn]
  induction n with
  | zero =>
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton]
    have hp := (Real.rpow_pos_of_pos (R_pos L 0) (-r)).le
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs := hstep n
    linarith

theorem Gamma_eq_h_power_mul_radius (q L : ℝ) (n : ℕ) :
    Gamma q L n = h L ^ beta q * R L n ^ nu q := by
  rw [Gamma_eq_exp, h, ← Real.exp_mul, radius_power_eq_exp, ←Real.exp_add]
  congr 1
  ring

theorem Gamma_div_radius_pow (q L : ℝ) (n j : ℕ) :
    Gamma q L n / R L n^j = h L ^ beta q * R L n^(nu q-(j:ℝ)) := by
  rw [Gamma_eq_h_power_mul_radius,Real.rpow_sub (R_pos L n),Real.rpow_natCast]
  ring

/-- Exact inner-to-outer Hessian ratio on page 31, with observed index n+1. -/
theorem sharp_inner_ratio_eq (q L : ℝ) (n : ℕ) :
    R L (n+1)^(nu q-3) * radialRatio L (n+1)^nu q / R L n^(nu q-3) =
      Real.exp (-L*((4*nu q-6)*((n:ℝ)+1)+3)) := by
  rw [radius_power_eq_exp,radialRatio_eq_exp,←Real.exp_mul,
    radius_power_eq_exp,←Real.exp_add,←Real.exp_sub]
  congr 1
  push_cast
  ring

theorem sharp_inner_le_outer (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    R L (n+1)^(nu q-3) * radialRatio L (n+1)^nu q ≤ R L n^(nu q-3) := by
  have hpos := Real.rpow_pos_of_pos (R_pos L n) (nu q-3)
  apply (div_le_one hpos).mp
  rw [sharp_inner_ratio_eq,Real.exp_le_one_iff]
  have hnu := two_lt_nu hq
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hp : 0 ≤ (4*nu q-6)*((n:ℝ)+1)+3 := by
    nlinarith [mul_nonneg (show 0 ≤ 4*nu q-6 by linarith) (show 0 ≤ (n:ℝ)+1 by linarith)]
  nlinarith [mul_nonneg hL hp]


theorem radius_power_sum_le (hL : 0 ≤ L) (hr : 0 < r)
    (hdecay : Real.log 2 ≤ L*r) (m N : ℕ) :
    (∑j ∈ Finset.range N, R L (m+j)^r) ≤ 2 * R L m^r := by
  have hs := radius_power_tail hL hr hdecay m
  exact (hs.1.sum_le_tsum (Finset.range N)
    (fun j _ => (Real.rpow_pos_of_pos (R_pos L (m+j)) r).le)).trans hs.2

theorem inner_mass_sum_le (hq : 3 ≤ q) (hL : 0 ≤ L)
    (hdecay : Real.log 2 ≤ L*nu q) (n j N : ℕ) :
    (∑k ∈ Finset.range N, Gamma q L (n+1+k) / R L n^j) ≤
      2 * h L^beta q * (R L n^(nu q-(j:ℝ)) * radialRatio L n^nu q) := by
  have hs := radius_power_sum_le hL (nu_pos hq) hdecay (n+1) N
  have hfac : 0 ≤ h L^beta q / R L n^j :=
    div_nonneg (Real.rpow_pos_of_pos (h_pos L) _).le (pow_pos (R_pos L n) j).le
  have hid : R L (n+1)^nu q / R L n^j =
      R L n^(nu q-(j:ℝ)) * radialRatio L n^nu q := by
    rw [←Real.rpow_natCast (R L n) j]
    rw [radius_power_eq_exp,radius_power_eq_exp,radius_power_eq_exp,
      radialRatio_eq_exp,←Real.exp_mul,←Real.exp_sub,←Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (h L^beta q / R L n^j) * ∑k ∈ Finset.range N, R L (n+1+k)^nu q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Gamma_eq_h_power_mul_radius]
      ring
    _ ≤ (h L^beta q / R L n^j) * (2 * R L (n+1)^nu q) :=
      mul_le_mul_of_nonneg_left hs hfac
    _ = _ := by rw [←hid]; ring

theorem outer_hessian_sum_le (hq : 3 ≤ q) (hL : 0 ≤ L)
    (hdecay : Real.log 2 ≤ L*(3-nu q)) (n : ℕ) :
    (∑k ∈ Finset.range (n+1), Gamma q L k / R L k^3) ≤
      2 * h L^beta q * R L n^(nu q-3) := by
  have hr : 0 < 3-nu q := by linarith [nu_le_fifty_nine_div_twenty_eight hq]
  have hs := inverse_radius_power_sum hL hr hdecay n
  have he : -(3-nu q)=nu q-3 := by ring
  rw [he] at hs
  calc
    _ = h L^beta q * ∑k ∈ Finset.range (n+1), R L k^(nu q-3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simpa only [Nat.cast_ofNat] using Gamma_div_radius_pow q L k 3
    _ ≤ h L^beta q * (2 * R L n^(nu q-3)) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (h_pos L) _).le
    _ = _ := by ring

theorem decay_of_log_eight (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) :
    0 ≤ L ∧ Real.log 2 ≤ L*nu q ∧ Real.log 2 ≤ L*(3-nu q) := by
  have hL0 := (Real.log_pos (by norm_num : (1:ℝ)<8)).trans_le hL
  have hfour : Real.log (4:ℝ) ≤ L :=
    (Real.log_le_log (by norm_num) (by norm_num : (4:ℝ)≤8)).trans hL
  have he : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [he] at hfour
  have hn := nu_le_fifty_nine_div_twenty_eight hq
  have hn2 := two_lt_nu hq
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨hL0.le, ?_, ?_⟩
  · nlinarith [mul_nonneg hL0.le (show 0 ≤ nu q-1 by linarith)]
  · nlinarith [mul_nonneg hL0.le (show 0 ≤ (3-nu q)-1/2 by linarith)]

/-- The sharp outer-plus-inner Hessian mass sum from (4.2), uniformly in
    the number of finer sources. The observed index is n+1. -/
theorem sharp_hessian_mass_sum_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n N : ℕ) :
    (∑k ∈ Finset.range (n+1), Gamma q L k / R L k^3) +
      (∑k ∈ Finset.range N, Gamma q L (n+2+k) / R L (n+1)^3) ≤
      4 * h L^beta q * R L n^(nu q-3) := by
  obtain ⟨hL0, hnu, hinv⟩ := decay_of_log_eight hq hL
  have hout := outer_hessian_sum_le hq hL0 hinv n
  have hi := inner_mass_sum_le hq hL0 hnu (n+1) 3 N
  have hsharp := sharp_inner_le_outer hq hL0 n
  have hi' : (∑k ∈ Finset.range N, Gamma q L (n+2+k) / R L (n+1)^3) ≤
      2 * h L^beta q * R L n^(nu q-3) := by
    have hh := mul_le_mul_of_nonneg_left hsharp
      (show 0 ≤ 2 * h L^beta q from
        mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (h_pos L) _).le)
    have heNat : n+1+1=n+2 := by omega
    rw [heNat] at hi
    norm_num only [Nat.cast_ofNat] at hi
    exact hi.trans hh
  linarith


theorem radius_power_le_one (hL : 0 ≤ L) (hr : 0 ≤ r) (n : ℕ) :
    R L n^r ≤ 1 := by
  rw [radius_power_eq_exp,Real.exp_le_one_iff]
  nlinarith [mul_nonneg (mul_nonneg hL (sq_nonneg (n:ℝ))) hr]

theorem radial_ratio_power_le_one (hL : 0 ≤ L) (hr : 0 ≤ r) (n : ℕ) :
    radialRatio L n^r ≤ 1 := by
  rw [radialRatio_eq_exp,←Real.exp_mul,Real.exp_le_one_iff]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  nlinarith [mul_nonneg (mul_nonneg hL (show 0 ≤ 2*(n:ℝ)+1 by linarith)) hr]

/-- The absolute-mass gradient sum from (4.1), with an arbitrary finite
    number of finer sources and all coarser sources retained. -/
theorem gradient_mass_sum_le (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hsep : Real.log 2 ≤ 3*alpha q*L) (n N : ℕ) :
    (∑k ∈ Finset.range n, Gamma q L k / R L k^2) +
      (∑k ∈ Finset.range N, Gamma q L (n+1+k) / R L n^2) ≤
      4 * h L^beta q := by
  obtain ⟨hL0,hnu,_⟩ := decay_of_log_eight hq hL
  have hr : 0 < nu q-2 := sub_pos.mpr (two_lt_nu hq)
  have hdecay : Real.log 2 ≤ L*(nu q-2) := by
    rw [nu_sub_two hq]
    nlinarith only [hsep]
  have hs := radius_power_sum_le hL0 hr hdecay 0 n
  have hR0 : R L 0^(nu q-2)=1 := by simp [R]
  simp only [Nat.zero_add,hR0,mul_one] at hs
  have hout : (∑k ∈ Finset.range n, Gamma q L k / R L k^2) ≤ 2*h L^beta q := by
    calc
      _ = h L^beta q * ∑k ∈ Finset.range n, R L k^(nu q-2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simpa only [Nat.cast_ofNat] using Gamma_div_radius_pow q L k 2
      _ ≤ h L^beta q * 2 :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (h_pos L) _).le
      _ = _ := by ring
  have hi := inner_mass_sum_le hq hL0 hnu n 2 N
  norm_num only [Nat.cast_ofNat] at hi
  have hprod : R L n^(nu q-2) * radialRatio L n^nu q ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul (radius_power_le_one hL0 hr.le n)
        (radial_ratio_power_le_one hL0 (nu_pos hq).le n)
        (Real.rpow_pos_of_pos (radialRatio_pos L n) _).le (by norm_num)
      _ = 1 := by ring
  have hi' : (∑k ∈ Finset.range N, Gamma q L (n+1+k) / R L n^2) ≤ 2*h L^beta q := by
    exact hi.trans ((mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 2*h L^beta q from mul_nonneg (by norm_num)
        (Real.rpow_pos_of_pos (h_pos L) _).le)).trans_eq (mul_one _))
  linarith

end EulerLean.Scales.ExteriorHierarchySums
