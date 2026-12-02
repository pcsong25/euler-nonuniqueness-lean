import EulerLean.Patch.CircularMultiplier
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Genuine weighted infinite Fourier convolution estimates

Source: PDF pages83--84. Coefficient multiplication is the actual primary
discrete additive convolution, with summability proved before evaluating
its fiber sums or comparing infinite weighted norms. The source product
estimates do not assume a Banach algebra or a contour equation.
-/

noncomputable section
namespace EulerLean.Patch.WienerConvolution

open Set Filter
open scoped Topology

def convolution {G : Type*} [AddMonoid G] (f g : G → ℂ) : G → ℂ :=
  DiscreteConvolution.addConvolution (LinearMap.mul ℂ ℂ) f g

theorem convolution_eq_fiber_tsum {G : Type*} [AddMonoid G] (f g : G → ℂ) (n : G) :
    convolution f g n =
      ∑' p : (fun q : G × G => q.1 + q.2) ⁻¹' {n}, f p.1.1 * g p.1.2 := by
  have hset : DiscreteConvolution.addFiber n = (fun q : G × G => q.1 + q.2) ⁻¹' {n} := by
    ext p
    simp only [DiscreteConvolution.mem_addFiber, Set.mem_preimage, Set.mem_singleton_iff]
  unfold convolution DiscreteConvolution.addConvolution
  rw [hset]
  rfl

theorem convolution_eq_tsum_sub {G : Type*} [AddCommGroup G] (f g : G → ℂ) (n : G) :
    convolution f g n = ∑' m : G, f m * g (n - m) := by
  let e : G ≃ (fun q : G × G => q.1 + q.2) ⁻¹' {n} :=
    { toFun := fun m => ⟨(m, n - m), by simp⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := by
        intro p
        apply Subtype.ext
        change (p.1.1, n - p.1.1) = p.1
        apply Prod.ext
        · rfl
        change n - p.1.1 = p.1.2
        apply sub_eq_iff_eq_add.mpr
        simpa only [add_comm] using (show p.1.1 + p.1.2 = n from p.property).symm }
  rw [convolution_eq_fiber_tsum]
  exact (e.tsum_eq (fun p => f p.1.1 * g p.1.2)).symm

theorem absolute_convolution_rows {G : Type*} [AddMonoid G] (f g : G → ℂ)
    (hf : Summable (fun m => ‖f m‖)) (hg : Summable (fun m => ‖g m‖)) (n : G) :
    Summable (fun p : (fun q : G × G => q.1 + q.2) ⁻¹' {n} => ‖f p.1.1 * g p.1.2‖) :=
  (hf.mul_norm hg).subtype _

theorem weighted_bound_of_summable_pairs {G : Type*} [AddMonoid G]
    (w : G → ℝ) (hw : ∀ n, 0 ≤ w n) (f g : G → ℂ)
    (hNorm : Summable (fun p : G × G => ‖f p.1 * g p.2‖))
    (hWeighted : Summable (fun p : G × G => w (p.1 + p.2) * ‖f p.1 * g p.2‖)) :
    (∀ n : G, Summable (fun p : (fun q : G × G => q.1 + q.2) ⁻¹' {n} => f p.1.1 * g p.1.2)) ∧
      Summable (fun n => w n * ‖convolution f g n‖) ∧
      (∑' n, w n * ‖convolution f g n‖) ≤
        ∑' p : G × G, w (p.1 + p.2) * ‖f p.1 * g p.2‖ := by
  have hRows (n : G) : Summable
      (fun p : (fun q : G × G => q.1 + q.2) ⁻¹' {n} => ‖f p.1.1 * g p.1.2‖) :=
    hNorm.subtype _
  have hFiber := hWeighted.hasSum.tsum_fiberwise (fun p : G × G => p.1 + p.2)
  have hInner (n : G) :
      (∑' p : (fun q : G × G => q.1 + q.2) ⁻¹' {n}, w (p.1.1 + p.1.2) * ‖f p.1.1 * g p.1.2‖) =
        w n * ∑' p : (fun q : G × G => q.1 + q.2) ⁻¹' {n}, ‖f p.1.1 * g p.1.2‖ := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    rw [show p.1.1 + p.1.2 = n from p.property]
  have hBound (n : G) : w n * ‖convolution f g n‖ ≤
      ∑' p : (fun q : G × G => q.1 + q.2) ⁻¹' {n}, w (p.1.1 + p.1.2) * ‖f p.1.1 * g p.1.2‖ := by
    rw [convolution_eq_fiber_tsum, hInner]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hRows n)) (hw n)
  have hSummable : Summable (fun n => w n * ‖convolution f g n‖) :=
    hFiber.summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (norm_nonneg _)) hBound
  refine ⟨fun n => (hRows n).of_norm, hSummable, ?_⟩
  exact (Summable.tsum_le_tsum hBound hSummable hFiber.summable).trans_eq hFiber.tsum_eq

theorem weighted_algebra_bound {G : Type*} [AddMonoid G]
    (w : G → ℝ) (hw : ∀ n, 1 ≤ w n)
    (hmul : ∀ a b, w (a + b) ≤ w a * w b) (f g : G → ℂ)
    (hf : Summable (fun n => w n * ‖f n‖)) (hg : Summable (fun n => w n * ‖g n‖)) :
    (∀ n : G, Summable (fun p : (fun q : G × G => q.1 + q.2) ⁻¹' {n} => f p.1.1 * g p.1.2)) ∧
      Summable (fun n => w n * ‖convolution f g n‖) ∧
      (∑' n, w n * ‖convolution f g n‖) ≤ (∑' n, w n * ‖f n‖) * ∑' n, w n * ‖g n‖ := by
  have hw0 (n : G) : 0 ≤ w n := zero_le_one.trans (hw n)
  have hf0 : Summable (fun n => ‖f n‖) := hf.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (hw n))
  have hg0 : Summable (fun n => ‖g n‖) := hg.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (hw n))
  have hProduct := hf.mul_of_nonneg hg
    (fun n => mul_nonneg (hw0 n) (norm_nonneg _)) (fun n => mul_nonneg (hw0 n) (norm_nonneg _))
  have hDom (p : G × G) : w (p.1 + p.2) * ‖f p.1 * g p.2‖ ≤
      (w p.1 * ‖f p.1‖) * (w p.2 * ‖g p.2‖) := by
    rw [norm_mul]
    calc
      _ ≤ (w p.1 * w p.2) * (‖f p.1‖ * ‖g p.2‖) :=
        mul_le_mul_of_nonneg_right (hmul p.1 p.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hWeighted := hProduct.of_nonneg_of_le
    (fun p => mul_nonneg (hw0 _) (norm_nonneg _)) hDom
  obtain ⟨hRows, hSum, hBound⟩ := weighted_bound_of_summable_pairs w hw0 f g (hf0.mul_norm hg0) hWeighted
  refine ⟨hRows, hSum, hBound.trans ?_⟩
  exact (Summable.tsum_le_tsum hDom hWeighted hProduct).trans_eq
    (hf.tsum_mul_tsum hg hProduct).symm

theorem weighted_product_rule {G : Type*} [AddMonoid G]
    (w v : G → ℝ) (hw : ∀ n, 1 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hprod : ∀ a b, v (a + b) ≤ v a * w b + w a * v b) (f g : G → ℂ)
    (hf0 : Summable (fun n => w n * ‖f n‖)) (hf1 : Summable (fun n => v n * ‖f n‖))
    (hg0 : Summable (fun n => w n * ‖g n‖)) (hg1 : Summable (fun n => v n * ‖g n‖)) :
    (∀ n : G, Summable (fun p : (fun q : G × G => q.1 + q.2) ⁻¹' {n} => f p.1.1 * g p.1.2)) ∧
      Summable (fun n => v n * ‖convolution f g n‖) ∧
      (∑' n, v n * ‖convolution f g n‖) ≤
        (∑' n, v n * ‖f n‖) * (∑' n, w n * ‖g n‖) +
          (∑' n, w n * ‖f n‖) * (∑' n, v n * ‖g n‖) := by
  have hw0 (n : G) : 0 ≤ w n := zero_le_one.trans (hw n)
  have hfn : Summable (fun n => ‖f n‖) := hf0.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (hw n))
  have hgn : Summable (fun n => ‖g n‖) := hg0.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (hw n))
  have h10 := hf1.mul_of_nonneg hg0 (fun n => mul_nonneg (hv n) (norm_nonneg _))
    (fun n => mul_nonneg (hw0 n) (norm_nonneg _))
  have h01 := hf0.mul_of_nonneg hg1 (fun n => mul_nonneg (hw0 n) (norm_nonneg _))
    (fun n => mul_nonneg (hv n) (norm_nonneg _))
  have hDom (p : G × G) : v (p.1 + p.2) * ‖f p.1 * g p.2‖ ≤
      (v p.1 * ‖f p.1‖) * (w p.2 * ‖g p.2‖) + (w p.1 * ‖f p.1‖) * (v p.2 * ‖g p.2‖) := by
    rw [norm_mul]
    calc
      _ ≤ (v p.1 * w p.2 + w p.1 * v p.2) * (‖f p.1‖ * ‖g p.2‖) :=
        mul_le_mul_of_nonneg_right (hprod p.1 p.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hWeighted := (h10.add h01).of_nonneg_of_le
    (fun p => mul_nonneg (hv _) (norm_nonneg _)) hDom
  obtain ⟨hRows, hSum, hBound⟩ := weighted_bound_of_summable_pairs v hv f g (hfn.mul_norm hgn) hWeighted
  refine ⟨hRows, hSum, hBound.trans ?_⟩
  calc
    _ ≤ _ := Summable.tsum_le_tsum hDom hWeighted (h10.add h01)
    _ = _ := by rw [h10.tsum_add h01, ← hf1.tsum_mul_tsum hg0 h10, ← hf0.tsum_mul_tsum hg1 h01]

theorem first_weight_scalar {ρ a b c : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (_hc : 0 ≤ c) (htri : c ≤ a + b) :
    (1 + c) * Real.exp (ρ * c) ≤
      ((1 + a) * Real.exp (ρ * a)) * Real.exp (ρ * b) +
        Real.exp (ρ * a) * ((1 + b) * Real.exp (ρ * b)) := by
  have he : Real.exp (ρ * c) ≤ Real.exp (ρ * a) * Real.exp (ρ * b) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hρ)
  calc
    _ ≤ ((1 + a) + (1 + b)) * (Real.exp (ρ * a) * Real.exp (ρ * b)) :=
      mul_le_mul (by linarith only [htri]) he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem length_weight_laws {G : Type*} [AddMonoid G] (L : G → ℝ)
    (hL : ∀ n, 0 ≤ L n) (htri : ∀ a b, L (a + b) ≤ L a + L b) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ n, 1 ≤ Real.exp (ρ * L n)) ∧
      (∀ n, 0 ≤ (1 + L n) * Real.exp (ρ * L n)) ∧
      (∀ a b, Real.exp (ρ * L (a + b)) ≤ Real.exp (ρ * L a) * Real.exp (ρ * L b)) ∧
      (∀ a b, (1 + L (a + b)) * Real.exp (ρ * L (a + b)) ≤
        ((1 + L a) * Real.exp (ρ * L a)) * Real.exp (ρ * L b) +
          Real.exp (ρ * L a) * ((1 + L b) * Real.exp (ρ * L b))) := by
  refine ⟨fun n => Real.one_le_exp_iff.mpr (mul_nonneg hρ (hL n)), ?_, ?_, ?_⟩
  · intro n
    exact mul_nonneg (by linarith only [hL n]) (Real.exp_pos _).le
  · intro a b
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htri a b) hρ)
  · intro a b
    exact first_weight_scalar hρ (hL a) (hL b) (hL _) (htri a b)

theorem one_angle_weight_laws {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ m : ℤ, 1 ≤ CircularMultiplier.weight ρ 0 m) ∧
      (∀ m : ℤ, 0 ≤ CircularMultiplier.weight ρ 1 m) ∧
      (∀ m n : ℤ, CircularMultiplier.weight ρ 0 (m + n) ≤
        CircularMultiplier.weight ρ 0 m * CircularMultiplier.weight ρ 0 n) ∧
      (∀ m n : ℤ, CircularMultiplier.weight ρ 1 (m + n) ≤
        CircularMultiplier.weight ρ 1 m * CircularMultiplier.weight ρ 0 n +
          CircularMultiplier.weight ρ 0 m * CircularMultiplier.weight ρ 1 n) := by
  have htri (m n : ℤ) : |((m + n : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| := by
    rw [Int.cast_add]
    exact abs_add_le _ _
  simpa only [CircularMultiplier.weight, pow_zero, pow_one, one_mul] using
    length_weight_laws (fun m : ℤ => |(m : ℝ)|) (fun m => abs_nonneg _) htri hρ

theorem wiener_zero_convolution {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : ℤ → ℂ)
    (hf : Summable (fun m => CircularMultiplier.weight ρ 0 m * ‖f m‖))
    (hg : Summable (fun m => CircularMultiplier.weight ρ 0 m * ‖g m‖)) :
    Summable (fun m => CircularMultiplier.weight ρ 0 m * ‖convolution f g m‖) ∧
      CircularMultiplier.wienerNorm ρ 0 (convolution f g) ≤
        CircularMultiplier.wienerNorm ρ 0 f * CircularMultiplier.wienerNorm ρ 0 g := by
  have h := one_angle_weight_laws hρ
  exact (weighted_algebra_bound (CircularMultiplier.weight ρ 0) h.1 h.2.2.1 f g hf hg).2

theorem wiener_one_convolution {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : ℤ → ℂ)
    (hf : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖f m‖))
    (hg : Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖g m‖)) :
    Summable (fun m => CircularMultiplier.weight ρ 1 m * ‖convolution f g m‖) ∧
      CircularMultiplier.wienerNorm ρ 1 (convolution f g) ≤
        CircularMultiplier.wienerNorm ρ 1 f * CircularMultiplier.wienerNorm ρ 0 g +
          CircularMultiplier.wienerNorm ρ 0 f * CircularMultiplier.wienerNorm ρ 1 g := by
  have h := one_angle_weight_laws hρ
  have hm (m : ℤ) : CircularMultiplier.weight ρ 0 m ≤ CircularMultiplier.weight ρ 1 m := by
    simp only [CircularMultiplier.weight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [abs_nonneg (m : ℝ)])
  have hf0 := hf.of_nonneg_of_le (fun m => mul_nonneg ((CircularMultiplier.weight_pos ρ 0 m).le) (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (hm m) (norm_nonneg _))
  have hg0 := hg.of_nonneg_of_le (fun m => mul_nonneg ((CircularMultiplier.weight_pos ρ 0 m).le) (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (hm m) (norm_nonneg _))
  exact (weighted_product_rule (CircularMultiplier.weight ρ 0) (CircularMultiplier.weight ρ 1)
    h.1 h.2.1 h.2.2.2 f g hf0 hf hg0 hg).2

def pairWeight (ρ : ℝ) (k : ℕ) (p : ℤ × ℤ) : ℝ :=
  (1 + |(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ k * Real.exp (ρ * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))

def pairWienerNorm (ρ : ℝ) (k : ℕ) (f : ℤ × ℤ → ℂ) : ℝ :=
  ∑' p : ℤ × ℤ, pairWeight ρ k p * ‖f p‖

theorem pairWeight_pos (ρ : ℝ) (k : ℕ) (p : ℤ × ℤ) : 0 < pairWeight ρ k p := by
  unfold pairWeight
  positivity

theorem pair_weight_laws {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ p : ℤ × ℤ, 1 ≤ pairWeight ρ 0 p) ∧
      (∀ p : ℤ × ℤ, 0 ≤ pairWeight ρ 1 p) ∧
      (∀ p q : ℤ × ℤ, pairWeight ρ 0 (p + q) ≤ pairWeight ρ 0 p * pairWeight ρ 0 q) ∧
      (∀ p q : ℤ × ℤ, pairWeight ρ 1 (p + q) ≤
        pairWeight ρ 1 p * pairWeight ρ 0 q + pairWeight ρ 0 p * pairWeight ρ 1 q) := by
  let L : ℤ × ℤ → ℝ := fun p => |(p.1 : ℝ)| + |(p.2 : ℝ)|
  have hL (p : ℤ × ℤ) : 0 ≤ L p := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have htri (p q : ℤ × ℤ) : L (p + q) ≤ L p + L q := by
    dsimp only [L, Prod.fst_add, Prod.snd_add]
    rw [Int.cast_add, Int.cast_add]
    linarith only [abs_add_le (p.1 : ℝ) q.1, abs_add_le (p.2 : ℝ) q.2]
  simpa only [pairWeight, pow_zero, pow_one, one_mul, L, add_assoc] using
    length_weight_laws L hL htri hρ

theorem pair_zero_convolution {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : ℤ × ℤ → ℂ)
    (hf : Summable (fun p => pairWeight ρ 0 p * ‖f p‖))
    (hg : Summable (fun p => pairWeight ρ 0 p * ‖g p‖)) :
    Summable (fun p => pairWeight ρ 0 p * ‖convolution f g p‖) ∧
      pairWienerNorm ρ 0 (convolution f g) ≤ pairWienerNorm ρ 0 f * pairWienerNorm ρ 0 g := by
  have h := pair_weight_laws hρ
  exact (weighted_algebra_bound (pairWeight ρ 0) h.1 h.2.2.1 f g hf hg).2

theorem pair_one_convolution {ρ : ℝ} (hρ : 0 ≤ ρ) (f g : ℤ × ℤ → ℂ)
    (hf : Summable (fun p => pairWeight ρ 1 p * ‖f p‖))
    (hg : Summable (fun p => pairWeight ρ 1 p * ‖g p‖)) :
    Summable (fun p => pairWeight ρ 1 p * ‖convolution f g p‖) ∧
      pairWienerNorm ρ 1 (convolution f g) ≤
        pairWienerNorm ρ 1 f * pairWienerNorm ρ 0 g + pairWienerNorm ρ 0 f * pairWienerNorm ρ 1 g := by
  have h := pair_weight_laws hρ
  have hm (p : ℤ × ℤ) : pairWeight ρ 0 p ≤ pairWeight ρ 1 p := by
    simp only [pairWeight, pow_zero, pow_one, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (by linarith only [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)])
  have hf0 := hf.of_nonneg_of_le (fun p => mul_nonneg (pairWeight_pos ρ 0 p).le (norm_nonneg _))
    (fun p => mul_le_mul_of_nonneg_right (hm p) (norm_nonneg _))
  have hg0 := hg.of_nonneg_of_le (fun p => mul_nonneg (pairWeight_pos ρ 0 p).le (norm_nonneg _))
    (fun p => mul_le_mul_of_nonneg_right (hm p) (norm_nonneg _))
  exact (weighted_product_rule (pairWeight ρ 0) (pairWeight ρ 1)
    h.1 h.2.1 h.2.2.2 f g hf0 hf hg0 hg).2

end EulerLean.Patch.WienerConvolution
