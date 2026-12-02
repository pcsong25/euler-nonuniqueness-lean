import EulerLean.Patch.WienerProjections
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# A genuine contraction construction of the three low-mode coordinates

Source: PDF page82, (7.14). The literal map Phi uses the actual source
weighted convolution square and cube, the zero projection with coefficient
-1/2, and the two first-mode projections with coefficients -1 and -1/3.
Every product is the previously constructed genuine continuous bilinear
convolution on the complete weighted space, with norm at most one.

For ||v||<=1/16, Phi maps the actual closed ball ||ell||<=2||v||^2 into
itself and contracts there by1/2. The primary Banach theorem constructs
its unique fixed point. Its low-mode support is derived from Phi; it is
not an input fixed-point or chart field. Genuine weighted summability of
physical ell at the next derivative order is proved, with norm at most
4||v||^2. At k=1 this is the manuscript's quadratic order-two bound.
When v has no low modes, the resulting r=v+ell satisfies all three
literal coefficient equations and has high projection v.

No analytic/differentiable dependence of ell on v, real-symmetry result,
physical area/centroid identification, contour equation or evolution is
claimed by this slice. Those require separate, actual bridges.
-/

noncomputable section
namespace EulerLean.Patch.WienerLowChart
open Set Metric WeightedWienerSpace WienerProjections
open scoped NNReal Topology

def firstModes : Space ℤ →L[ℂ] Space ℤ := operator {-1, 1}

theorem norm_firstModes_le (x : Space ℤ) : ‖firstModes x‖ ≤ ‖x‖ := norm_mask_le {-1, 1} x

theorem norm_zeroMode_le (x : Space ℤ) : ‖zeroMode x‖ ≤ ‖x‖ := norm_mask_le {0} x

variable {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ)

def square (r : Space ℤ) : Space ℤ := productOperator hρ k r r
def cube (r : Space ℤ) : Space ℤ := productOperator hρ k r (square hρ k r)

def rhs (x y : Space ℤ) : Space ℤ :=
  (-1 / 2 : ℂ) • zeroMode x - firstModes x + (-1 / 3 : ℂ) • firstModes y

def phi (v ell : Space ℤ) : Space ℤ := rhs (square hρ k (v + ell)) (cube hρ k (v + ell))

theorem norm_product_le (x y : Space ℤ) :
    ‖productOperator hρ k x y‖ ≤ ‖x‖ * ‖y‖ :=
  WeightedWienerAlgebra.norm_multiply_le (CircularMultiplier.weight ρ k)
    (one_le_weight hρ k) (weight_submultiplicative hρ k) x y

theorem norm_square_le (r : Space ℤ) : ‖square hρ k r‖ ≤ ‖r‖ ^ 2 := by
  simpa only [square, pow_two] using norm_product_le hρ k r r

theorem norm_cube_le (r : Space ℤ) : ‖cube hρ k r‖ ≤ ‖r‖ ^ 3 := by
  calc
    _ ≤ ‖r‖ * ‖square hρ k r‖ := norm_product_le hρ k r _
    _ ≤ ‖r‖ * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_left (norm_square_le hρ k r) (norm_nonneg _)
    _ = _ := by ring

theorem norm_rhs_le (x y : Space ℤ) :
    ‖rhs x y‖ ≤ (3 / 2 : ℝ) * ‖x‖ + (1 / 3 : ℝ) * ‖y‖ := by
  unfold rhs
  calc
    _ ≤ (‖(-1 / 2 : ℂ) • zeroMode x‖ + ‖firstModes x‖) +
        ‖(-1 / 3 : ℂ) • firstModes y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖x‖ + (1 / 3 : ℝ) * ‖y‖ := by
      simp only [norm_smul]
      norm_num
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (norm_zeroMode_le _) (by norm_num))
        (norm_firstModes_le _)) (mul_le_mul_of_nonneg_left (norm_firstModes_le _) (by norm_num))
    _ = _ := by ring

theorem norm_phi_le (v ell : Space ℤ) :
    ‖phi hρ k v ell‖ ≤ (3 / 2 : ℝ) * ‖v + ell‖ ^ 2 + (1 / 3 : ℝ) * ‖v + ell‖ ^ 3 := by
  calc
    _ ≤ (3 / 2 : ℝ) * ‖square hρ k (v + ell)‖ + (1 / 3 : ℝ) * ‖cube hρ k (v + ell)‖ :=
      norm_rhs_le _ _
    _ ≤ _ := by gcongr; exact norm_square_le hρ k _; exact norm_cube_le hρ k _

theorem norm_add_le_small (v ell : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (hell : ‖ell‖ ≤ 2 * ‖v‖ ^ 2) :
    ‖v + ell‖ ≤ (9 / 8 : ℝ) * ‖v‖ ∧ ‖v + ell‖ ≤ 1 / 8 := by
  have h := norm_add_le v ell
  have hn := norm_nonneg v
  have he : 2 * ‖v‖ ^ 2 ≤ (1 / 8 : ℝ) * ‖v‖ := by nlinarith
  constructor <;> nlinarith

theorem phi_maps_ball (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) :
    MapsTo (phi hρ k v) (closedBall 0 (2 * ‖v‖ ^ 2)) (closedBall 0 (2 * ‖v‖ ^ 2)) := by
  intro ell hell
  rw [mem_closedBall_zero_iff] at hell ⊢
  have ha := norm_add_le_small v ell hv hell
  have hs : ‖v + ell‖ ^ 2 ≤ (81 / 64 : ℝ) * ‖v‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖v + ell‖ - (9 / 8 : ℝ) * ‖v‖), ha.1, norm_nonneg (v + ell), norm_nonneg v]
  have hc : ‖v + ell‖ ^ 3 ≤ (1 / 8 : ℝ) * ‖v + ell‖ ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg ‖v + ell‖)]
  have hb := norm_phi_le hρ k v ell
  nlinarith only [hb, hs, hc, sq_nonneg ‖v‖]


theorem product_difference (x y X Y : Space ℤ) :
    productOperator hρ k x X - productOperator hρ k y Y =
      productOperator hρ k x (X - Y) + productOperator hρ k (x - y) Y := by
  rw [map_sub, map_sub]
  simp only [_root_.sub_apply]
  abel

theorem norm_square_sub_le (x y : Space ℤ) :
    ‖square hρ k x - square hρ k y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  unfold square
  rw [product_difference]
  calc
    _ ≤ ‖productOperator hρ k x (x - y)‖ + ‖productOperator hρ k (x - y) y‖ := norm_add_le _ _
    _ ≤ ‖x‖ * ‖x - y‖ + ‖x - y‖ * ‖y‖ := add_le_add
      (norm_product_le hρ k _ _) (norm_product_le hρ k _ _)
    _ = _ := by ring

theorem norm_cube_sub_le (x y : Space ℤ) :
    ‖cube hρ k x - cube hρ k y‖ ≤
      (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) * ‖x - y‖ := by
  unfold cube
  rw [product_difference]
  calc
    _ ≤ ‖productOperator hρ k x (square hρ k x - square hρ k y)‖ +
        ‖productOperator hρ k (x - y) (square hρ k y)‖ := norm_add_le _ _
    _ ≤ ‖x‖ * ‖square hρ k x - square hρ k y‖ + ‖x - y‖ * ‖square hρ k y‖ :=
      add_le_add (norm_product_le hρ k _ _) (norm_product_le hρ k _ _)
    _ ≤ ‖x‖ * ((‖x‖ + ‖y‖) * ‖x - y‖) + ‖x - y‖ * ‖y‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_square_sub_le hρ k x y) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_square_le hρ k y) (norm_nonneg _))
    _ = _ := by ring

theorem phi_difference (v ell ell' : Space ℤ) :
    phi hρ k v ell - phi hρ k v ell' = rhs
      (square hρ k (v + ell) - square hρ k (v + ell'))
      (cube hρ k (v + ell) - cube hρ k (v + ell')) := by
  simp only [phi, rhs, map_sub, smul_sub]
  abel

theorem contraction_bound (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) (ell ell' : Space ℤ)
    (hell : ‖ell‖ ≤ 2 * ‖v‖ ^ 2) (hell' : ‖ell'‖ ≤ 2 * ‖v‖ ^ 2) :
    ‖phi hρ k v ell - phi hρ k v ell'‖ ≤ (1 / 2 : ℝ) * ‖ell - ell'‖ := by
  have hx := (norm_add_le_small v ell hv hell).2
  have hy := (norm_add_le_small v ell' hv hell').2
  have hd : (v + ell) - (v + ell') = ell - ell' := by abel
  have hs : ‖square hρ k (v + ell) - square hρ k (v + ell')‖ ≤
      (1 / 4 : ℝ) * ‖ell - ell'‖ := by
    have hh := norm_square_sub_le hρ k (v + ell) (v + ell')
    rw [hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hx, hy]) (norm_nonneg _))
  have hc : ‖cube hρ k (v + ell) - cube hρ k (v + ell')‖ ≤
      (3 / 64 : ℝ) * ‖ell - ell'‖ := by
    have hh := norm_cube_sub_le hρ k (v + ell) (v + ell')
    rw [hd] at hh
    have hb : ‖v + ell‖ ^ 2 + ‖v + ell‖ * ‖v + ell'‖ + ‖v + ell'‖ ^ 2 ≤ (3 / 64 : ℝ) := by
      calc
        _ ≤ (1 / 8 : ℝ) ^ 2 + (1 / 8 : ℝ) * (1 / 8 : ℝ) + (1 / 8 : ℝ) ^ 2 := by gcongr
        _ = _ := by norm_num
    exact hh.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [phi_difference]
  have hh := norm_rhs_le (square hρ k (v + ell) - square hρ k (v + ell'))
    (cube hρ k (v + ell) - cube hρ k (v + ell'))
  nlinarith only [hh, hs, hc, norm_nonneg (ell - ell')]


theorem low_mask {s : Set ℤ} (hs : s ⊆ lowSet) (x : Space ℤ) : low (mask s x) = mask s x := by
  change mask lowSet (mask s x) = mask s x
  rw [mask_inter, inter_eq_right.mpr hs]

theorem low_zeroMode (x : Space ℤ) : low (zeroMode x) = zeroMode x := by
  apply low_mask
  intro m hm
  rw [Set.mem_singleton_iff] at hm
  subst m
  norm_num [lowSet]

theorem low_firstModes (x : Space ℤ) : low (firstModes x) = firstModes x := by
  apply low_mask
  intro m hm
  simp only [mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl <;> norm_num [lowSet]

theorem low_phi (v ell : Space ℤ) : low (phi hρ k v ell) = phi hρ k v ell := by
  simp only [phi, rhs, map_add, map_sub, map_smul, low_zeroMode, low_firstModes]

theorem exists_unique_low_fixedPoint (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) :
    ∃ ell : Space ℤ, ‖ell‖ ≤ 2 * ‖v‖ ^ 2 ∧ low ell = ell ∧ phi hρ k v ell = ell ∧
      ∀ ell' : Space ℤ, ‖ell'‖ ≤ 2 * ‖v‖ ^ 2 → phi hρ k v ell' = ell' → ell' = ell := by
  let S : Set (Space ℤ) := closedBall 0 (2 * ‖v‖ ^ 2)
  have hmaps : MapsTo (phi hρ k v) S S := phi_maps_ball hρ k v hv
  have hC : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict (phi hρ k v) S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (phi hρ k v x) (phi hρ k v y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : Space ℤ) (y : Space ℤ)
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [dist_eq_norm, dist_eq_norm]
    exact contraction_bound hρ k v hv x y
      (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2)
  have hz : (0 : Space ℤ) ∈ S := by
    rw [mem_closedBall_zero_iff]
    simp only [norm_zero]
    positivity
  obtain ⟨ell, hell, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hC hz (edist_ne_top _ _)
  have hfix' : phi hρ k v ell = ell := hfix
  have hlow : low ell = ell := by
    rw [← hfix']
    exact low_phi hρ k v ell
  refine ⟨ell, mem_closedBall_zero_iff.mp hell, hlow, hfix', ?_⟩
  intro ell' hell' hfix''
  have hh := contraction_bound hρ k v hv ell' ell hell' (mem_closedBall_zero_iff.mp hell)
  rw [hfix'', hfix'] at hh
  have hn : ‖ell' - ell‖ = 0 := by nlinarith only [hh, norm_nonneg (ell' - ell)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)


theorem coefficient_rhs_zero (w : ℤ → ℝ) (x y : Space ℤ) :
    coefficients w (rhs x y) 0 = (-1 / 2 : ℂ) * coefficients w x 0 := by
  change (w 0 : ℂ)⁻¹ * ((-1 / 2 : ℂ) * mask {0} x 0 - mask {-1, 1} x 0 +
    (-1 / 3 : ℂ) * mask {-1, 1} y 0) = _
  simp only [mask]
  norm_num [coefficients]
  ring

theorem coefficient_rhs_first (w : ℤ → ℝ) (x y : Space ℤ) (m : ℤ) (hm : m = -1 ∨ m = 1) :
    coefficients w (rhs x y) m = -coefficients w x m - (1 / 3 : ℂ) * coefficients w y m := by
  change (w m : ℂ)⁻¹ * ((-1 / 2 : ℂ) * mask {0} x m - mask {-1, 1} x m +
    (-1 / 3 : ℂ) * mask {-1, 1} y m) = _
  rcases hm with rfl | rfl <;> norm_num [mask, coefficients] <;> ring

theorem coefficients_square (r : Space ℤ) :
    coefficients (CircularMultiplier.weight ρ k) (square hρ k r) =
      WienerConvolution.convolution (coefficients (CircularMultiplier.weight ρ k) r)
        (coefficients (CircularMultiplier.weight ρ k) r) := coefficients_productOperator hρ k r r

theorem coefficients_cube (r : Space ℤ) :
    coefficients (CircularMultiplier.weight ρ k) (cube hρ k r) =
      WienerConvolution.convolution (coefficients (CircularMultiplier.weight ρ k) r)
        (WienerConvolution.convolution (coefficients (CircularMultiplier.weight ρ k) r)
          (coefficients (CircularMultiplier.weight ρ k) r)) := by
  rw [cube, coefficients_productOperator, coefficients_square]

theorem fixedPoint_coefficients (v ell : Space ℤ) (hfix : phi hρ k v ell = ell) :
    let f := coefficients (CircularMultiplier.weight ρ k) (v + ell)
    coefficients (CircularMultiplier.weight ρ k) ell 0 =
        (-1 / 2 : ℂ) * WienerConvolution.convolution f f 0 ∧
      ∀ m : ℤ, m = -1 ∨ m = 1 → coefficients (CircularMultiplier.weight ρ k) ell m =
        -WienerConvolution.convolution f f m -
          (1 / 3 : ℂ) * WienerConvolution.convolution f (WienerConvolution.convolution f f) m := by
  dsimp only
  have h0 := coefficient_rhs_zero (CircularMultiplier.weight ρ k)
    (square hρ k (v + ell)) (cube hρ k (v + ell))
  have hm := coefficient_rhs_first (CircularMultiplier.weight ρ k)
    (square hρ k (v + ell)) (cube hρ k (v + ell))
  change coefficients (CircularMultiplier.weight ρ k) (phi hρ k v ell) 0 = _ at h0
  change ∀ m : ℤ, m = -1 ∨ m = 1 → coefficients (CircularMultiplier.weight ρ k) (phi hρ k v ell) m = _ at hm
  rw [hfix, coefficients_square] at h0
  simp_rw [hfix, coefficients_square, coefficients_cube] at hm
  exact ⟨h0, hm⟩

theorem low_gain_derivative (ell : Space ℤ) (hell : low ell = ell) :
    Summable (fun m : ℤ => CircularMultiplier.weight ρ (k + 1) m *
      ‖coefficients (CircularMultiplier.weight ρ k) ell m‖) ∧
      CircularMultiplier.wienerNorm ρ (k + 1) (coefficients (CircularMultiplier.weight ρ k) ell) ≤ 2 * ‖ell‖ := by
  have hs := summable_coefficients (CircularMultiplier.weight_pos ρ k) ell
  have hp (m : ℤ) : CircularMultiplier.weight ρ (k + 1) m *
      ‖coefficients (CircularMultiplier.weight ρ k) ell m‖ ≤
      2 * (CircularMultiplier.weight ρ k m * ‖coefficients (CircularMultiplier.weight ρ k) ell m‖) := by
    by_cases hm : m ∈ lowSet
    · have ha : |(m : ℝ)| ≤ 1 := by
        simp only [lowSet, mem_insert_iff, mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl <;> norm_num
      have hw : CircularMultiplier.weight ρ (k + 1) m ≤ 2 * CircularMultiplier.weight ρ k m := by
        unfold CircularMultiplier.weight
        rw [pow_succ]
        have hb := mul_le_mul_of_nonneg_left (show 1 + |(m : ℝ)| ≤ 2 by linarith only [ha])
          (pow_nonneg (by positivity : 0 ≤ 1 + |(m : ℝ)|) k)
        have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (ρ * |(m : ℝ)|)).le
        nlinarith only [hh]
      exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (by ring)
    · have hc := congrFun (coefficients_low (CircularMultiplier.weight ρ k) ell) m
      rw [hell, indicator_of_notMem hm] at hc
      rw [hc, norm_zero, mul_zero, mul_zero, mul_zero]
  have hs' := (hs.mul_left 2).of_nonneg_of_le
    (fun m => mul_nonneg (CircularMultiplier.weight_pos ρ (k + 1) m).le (norm_nonneg _)) hp
  refine ⟨hs', ?_⟩
  have hb := Summable.tsum_le_tsum hp hs' (hs.mul_left 2)
  rw [hs.tsum_mul_left, ← norm_eq_weighted_sum (CircularMultiplier.weight_pos ρ k) ell] at hb
  exact hb

theorem exists_low_fixedPoint_with_gain (v : Space ℤ) (hv : ‖v‖ ≤ 1 / 16) :
    ∃ ell : Space ℤ, ‖ell‖ ≤ 2 * ‖v‖ ^ 2 ∧ low ell = ell ∧ phi hρ k v ell = ell ∧
      Summable (fun m : ℤ => CircularMultiplier.weight ρ (k + 1) m *
        ‖coefficients (CircularMultiplier.weight ρ k) ell m‖) ∧
      CircularMultiplier.wienerNorm ρ (k + 1) (coefficients (CircularMultiplier.weight ρ k) ell) ≤ 4 * ‖v‖ ^ 2 := by
  obtain ⟨ell, hell, hlow, hfix, _⟩ := exists_unique_low_fixedPoint hρ k v hv
  have hg := low_gain_derivative (ρ := ρ) k ell hlow
  exact ⟨ell, hell, hlow, hfix, hg.1, hg.2.trans (by nlinarith only [hell])⟩


theorem phi_zero : phi hρ k 0 0 = 0 := by
  simp only [phi, rhs, square, cube, map_zero, smul_zero, sub_zero, add_zero]

theorem source_constraints (v ell : Space ℤ) (hv : low v = 0) (hfix : phi hρ k v ell = ell) :
    let r := v + ell
    let f := coefficients (CircularMultiplier.weight ρ k) r
    high r = v ∧ f 0 = (-1 / 2 : ℂ) * WienerConvolution.convolution f f 0 ∧
      ∀ m : ℤ, m = -1 ∨ m = 1 → f m = -WienerConvolution.convolution f f m -
        (1 / 3 : ℂ) * WienerConvolution.convolution f (WienerConvolution.convolution f f) m := by
  dsimp only
  have hell : low ell = ell := by
    rw [← hfix]
    exact low_phi hρ k v ell
  have hrlow : low (v + ell) = ell := by rw [map_add, hv, hell, zero_add]
  have hcoef (m : ℤ) (hm : m ∈ lowSet) :
      coefficients (CircularMultiplier.weight ρ k) (v + ell) m =
        coefficients (CircularMultiplier.weight ρ k) ell m := by
    have hh := congrArg (fun x : Space ℤ => coefficients (CircularMultiplier.weight ρ k) x m) hrlow
    rw [coefficients_low, indicator_of_mem hm] at hh
    exact hh
  obtain ⟨h0, hm⟩ := fixedPoint_coefficients hρ k v ell hfix
  refine ⟨?_, (hcoef 0 (by norm_num [lowSet])).trans h0, ?_⟩
  · have hh := low_add_high (v + ell)
    rw [hrlow] at hh
    exact (add_left_cancel (show ell + high (v + ell) = ell + v by simpa only [add_comm v ell] using hh))
  · intro m hsign
    have hmem : m ∈ lowSet := by rcases hsign with rfl | rfl <;> norm_num [lowSet]
    exact (hcoef m hmem).trans (hm m hsign)

end EulerLean.Patch.WienerLowChart
