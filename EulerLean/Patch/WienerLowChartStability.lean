import EulerLean.Patch.WienerReality

/-!
# Genuine stability and a selected low-mode coordinate map

Source: PDF page82. The actual bilinear convolution estimates bound
Phi(v,ell)-Phi(w,e) by 2(||v||+||w||)(||v-w||+||ell-e||) on the proved
fixed-point balls. Absorbing the actual contraction term gives
||ell-e||<=4(||v||+||w||)||v-w|| for the genuine fixed points.

The selected map is chosen from the PROVED Banach construction inside
||v||<=1/16 and set to zero outside that ball. Its fixed-point equation,
low support, quadratic size, next-order weighted summability, literal
coefficient constraints and preservation of real symmetry are all derived.
It is Lipschitz with constant1/2 and continuous ON the closed input ball;
no regularity of the arbitrary outside extension is asserted.

No analytic/C1 chart dependence, physical area/centroid identification,
contour equation or evolution is assumed or asserted by this slice.
-/

noncomputable section
namespace EulerLean.Patch.WienerLowChartStability
open Set Metric WeightedWienerSpace WienerProjections WienerLowChart WienerReality
open scoped NNReal Topology

variable {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)

theorem rhs_sub (x y X Y : Space ℤ) : rhs x X - rhs y Y = rhs (x - y) (X - Y) := by
  simp only [rhs, map_sub, smul_sub]
  abel

theorem two_data_bound (v w ell e : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16)
    (hell : ‖ell‖ ≤ 2 * ‖v‖ ^ 2) (he : ‖e‖ ≤ 2 * ‖w‖ ^ 2) :
    ‖phi hρ k v ell - phi hρ k w e‖ ≤
      2 * (‖v‖ + ‖w‖) * (‖v - w‖ + ‖ell - e‖) := by
  have hx := norm_add_le_small v ell hv hell
  have hy := norm_add_le_small w e hw he
  have h11 : ‖v + ell‖ ^ 2 ≤ (1 / 8 : ℝ) * ‖v + ell‖ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (norm_nonneg (v + ell))]
  have h12 : ‖v + ell‖ * ‖w + e‖ ≤ (1 / 8 : ℝ) * ‖v + ell‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hy.2 (norm_nonneg (v + ell))]
  have h22 : ‖w + e‖ ^ 2 ≤ (1 / 8 : ℝ) * ‖w + e‖ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (norm_nonneg (w + e))]
  have hquad : ‖v + ell‖ ^ 2 + ‖v + ell‖ * ‖w + e‖ + ‖w + e‖ ^ 2 ≤
      (1 / 4 : ℝ) * (‖v + ell‖ + ‖w + e‖) := by
    nlinarith only [h11, h12, h22, norm_nonneg (w + e)]
  have hfactor : (3 / 2 : ℝ) * (‖v + ell‖ + ‖w + e‖) +
      (1 / 3 : ℝ) * (‖v + ell‖ ^ 2 + ‖v + ell‖ * ‖w + e‖ + ‖w + e‖ ^ 2) ≤
      2 * (‖v‖ + ‖w‖) := by
    nlinarith only [hquad, hx.1, hy.1, norm_nonneg v, norm_nonneg w]
  have hdelta : ‖(v + ell) - (w + e)‖ ≤ ‖v - w‖ + ‖ell - e‖ := by
    rw [show (v + ell) - (w + e) = (v - w) + (ell - e) by abel]
    exact norm_add_le _ _
  rw [phi, phi, rhs_sub]
  calc
    _ ≤ (3 / 2 : ℝ) * ‖square hρ k (v + ell) - square hρ k (w + e)‖ +
        (1 / 3 : ℝ) * ‖cube hρ k (v + ell) - cube hρ k (w + e)‖ := norm_rhs_le _ _
    _ ≤ (3 / 2 : ℝ) * ((‖v + ell‖ + ‖w + e‖) * ‖(v + ell) - (w + e)‖) +
        (1 / 3 : ℝ) * ((‖v + ell‖ ^ 2 + ‖v + ell‖ * ‖w + e‖ + ‖w + e‖ ^ 2) *
          ‖(v + ell) - (w + e)‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_square_sub_le hρ k _ _) (by norm_num))
        (mul_le_mul_of_nonneg_left (norm_cube_sub_le hρ k _ _) (by norm_num))
    _ = ((3 / 2 : ℝ) * (‖v + ell‖ + ‖w + e‖) +
        (1 / 3 : ℝ) * (‖v + ell‖ ^ 2 + ‖v + ell‖ * ‖w + e‖ + ‖w + e‖ ^ 2)) *
          ‖(v + ell) - (w + e)‖ := by ring
    _ ≤ _ := mul_le_mul hfactor hdelta (norm_nonneg _) (by positivity)

theorem fixedPoint_tame (v w ell e : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16)
    (hell : ‖ell‖ ≤ 2 * ‖v‖ ^ 2) (he : ‖e‖ ≤ 2 * ‖w‖ ^ 2)
    (hfix : phi hρ k v ell = ell) (hfix' : phi hρ k w e = e) :
    ‖ell - e‖ ≤ 4 * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  have hh := two_data_bound hρ k v w ell e hv hw hell he
  rw [hfix, hfix'] at hh
  have hs : ‖v‖ + ‖w‖ ≤ (1 / 8 : ℝ) := by linarith only [hv, hw]
  have hAbs : 2 * (‖v‖ + ‖w‖) * ‖ell - e‖ ≤ (1 / 4 : ℝ) * ‖ell - e‖ :=
    mul_le_mul_of_nonneg_right (by linarith only [hs]) (norm_nonneg _)
  have hSD : 0 ≤ (‖v‖ + ‖w‖) * ‖v - w‖ := mul_nonneg (by positivity) (norm_nonneg _)
  nlinarith only [hh, hAbs, hSD]

def chart (v : Space ℤ) : Space ℤ :=
  if hv : ‖v‖ ≤ 1 / 16 then Classical.choose (exists_unique_low_fixedPoint hρ k v hv) else 0

theorem chart_spec (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) :
    ‖chart hρ k v‖ ≤ 2 * ‖v‖ ^ 2 ∧ low (chart hρ k v) = chart hρ k v ∧
      phi hρ k v (chart hρ k v) = chart hρ k v ∧
      ∀ ell : Space ℤ, ‖ell‖ ≤ 2 * ‖v‖ ^ 2 → phi hρ k v ell = ell → ell = chart hρ k v := by
  rw [chart, dif_pos hv]
  exact Classical.choose_spec (exists_unique_low_fixedPoint hρ k v hv)

theorem chart_tame (v w : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hw : ‖w‖ ≤ 1 / 16) :
    ‖chart hρ k v - chart hρ k w‖ ≤ 4 * (‖v‖ + ‖w‖) * ‖v - w‖ :=
  fixedPoint_tame hρ k v w _ _ hv hw (chart_spec hρ k v hv).1 (chart_spec hρ k w hw).1
    (chart_spec hρ k v hv).2.2.1 (chart_spec hρ k w hw).2.2.1

theorem chart_lipschitzOn : LipschitzOnWith (1 / 2 : ℝ≥0) (chart hρ k) (closedBall 0 (1 / 16)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [mem_closedBall_zero_iff] at hv hw
  have hh := chart_tame hρ k v w hv hw
  have hs : 4 * (‖v‖ + ‖w‖) ≤ (1 / 2 : ℝ) := by linarith only [hv, hw]
  change dist (chart hρ k v) (chart hρ k w) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist v w
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  simpa only [dist_eq_norm] using hh.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem chart_continuousOn : ContinuousOn (chart hρ k) (closedBall 0 (1 / 16)) :=
  (chart_lipschitzOn hρ k).continuousOn

theorem chart_zero : chart hρ k 0 = 0 := by
  have hh := (chart_spec hρ k 0 (by simp)).1
  simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, norm_le_zero_iff] using hh

theorem chart_real (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hreal : reality v = v) :
    reality (chart hρ k v) = chart hρ k v := by
  obtain ⟨ell, hell, _, hR, hfix, _, _⟩ := exists_real_low_fixedPoint hρ k v hv hreal
  have he : ell = chart hρ k v := (chart_spec hρ k v hv).2.2.2 ell hell hfix
  rwa [he] at hR


theorem chart_gain (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) :
    Summable (fun m : ℤ => CircularMultiplier.weight ρ (k + 1) m *
      ‖coefficients (CircularMultiplier.weight ρ k) (chart hρ k v) m‖) ∧
      CircularMultiplier.wienerNorm ρ (k + 1)
        (coefficients (CircularMultiplier.weight ρ k) (chart hρ k v)) ≤ 4 * ‖v‖ ^ 2 := by
  have hs := chart_spec hρ k v hv
  have hg := low_gain_derivative (ρ := ρ) k (chart hρ k v) hs.2.1
  exact ⟨hg.1, hg.2.trans (by nlinarith only [hs.1])⟩

theorem chart_source_constraints (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hhigh : low v = 0) :
    let r := v + chart hρ k v
    let f := coefficients (CircularMultiplier.weight ρ k) r
    high r = v ∧ f 0 = (-1 / 2 : ℂ) * WienerConvolution.convolution f f 0 ∧
      ∀ m : ℤ, m = -1 ∨ m = 1 → f m = -WienerConvolution.convolution f f m -
        (1 / 3 : ℂ) * WienerConvolution.convolution f (WienerConvolution.convolution f f) m :=
  source_constraints hρ k v (chart hρ k v) hhigh (chart_spec hρ k v hv).2.2.1

end EulerLean.Patch.WienerLowChartStability
