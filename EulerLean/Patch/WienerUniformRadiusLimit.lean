/-
Actual strong convergence from bounded analytic coefficients, PDF86.
A genuine larger-radius norm bound and uniform convergence of each
physical Fourier coefficient imply strong uniform convergence at every
strictly smaller radius. Finite sums first prove actual summability of
the limiting coefficients; the certified exponential tail then controls
both tails uniformly before the finite-coordinate limit is used.
No convergence of a nonlinear operator or time derivative is assumed.
-/
import EulerLean.Patch.WienerPositiveRadiusGeometry

noncomputable section
namespace EulerLean.Patch.WienerUniformRadiusLimit
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open WienerRadiusCompact FourierAnalyticTail WienerProjections
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem bounded_coefficient_limit {σ M : ℝ} (k : ℕ) {F : ℕ → E} {f : ℤ → ℂ}
    (hM : ∀ n,‖F n‖≤M)
    (hf : ∀ m,Tendsto (fun n => coefficients (weight σ k) (F n) m) atTop (𝓝 (f m))) :
    Summable (fun m => weight σ k m*‖f m‖) ∧ wienerNorm σ k f≤M := by
  have hsum (s : Finset ℤ) : ∑ m∈s,weight σ k m*‖f m‖≤M := by
    have ht := tendsto_finsetSum s (fun m _ => (hf m).norm.const_mul (weight σ k m))
    apply le_of_tendsto ht
    filter_upwards [] with n
    exact ((summable_coefficients (weight_pos σ k) (F n)).sum_le_tsum s
      (fun m _ => mul_nonneg (weight_pos σ k m).le (norm_nonneg _))).trans
      ((norm_eq_wienerNorm σ k (F n)).symm.le.trans (hM n))
  exact ⟨summable_of_sum_le (fun m => mul_nonneg (weight_pos σ k m).le (norm_nonneg _)) hsum,
    Real.tsum_le_of_sum_le (fun m => mul_nonneg (weight_pos σ k m).le (norm_nonneg _)) hsum⟩

theorem norm_finiteProjection_le (s : Finset ℤ) (g : E) :
    ‖finiteProjection s g‖≤∑ m∈s,‖g m‖ := by
  classical
  simp only [finiteProjection,_root_.sum_apply]
  exact (norm_sum_le s (fun m => coordinate m g)).trans_eq (by
    apply Finset.sum_congr rfl
    intro m hm
    rw [coordinate_apply,lp.norm_single (by norm_num : (0:ℝ≥0∞)<1)])

theorem uniform_restriction {α : Type*} {ρ σ M : ℝ} (hrs : ρ<σ) (k : ℕ)
    {F : ℕ → α → E} {f : α → ℤ → ℂ} (hM : ∀ n a,‖F n a‖≤M)
    (hf : ∀ m,TendstoUniformly (fun n a => coefficients (weight σ k) (F n a) m)
      (fun a => f a m) atTop) :
    ∃ H : α → E,
      (∀ a,coefficients (weight σ k) (H a)=f a ∧ ‖H a‖≤M) ∧
      TendstoUniformly (fun n a => radiusOperator hrs.le k (F n a))
        (fun a => radiusOperator hrs.le k (H a)) atTop := by
  have hs (a : α) := bounded_coefficient_limit k (fun n => hM n a) (fun m => (hf m).tendsto_at a)
  let H : α → E := fun a => ofCoefficients (weight_pos σ k) (f a) (hs a).1
  have hcoeff (a : α) : coefficients (weight σ k) (H a)=f a :=
    coefficients_ofCoefficients (weight_pos σ k) (f a) (hs a).1
  have hH (a : α) : ‖H a‖≤M := by
    rw [norm_eq_wienerNorm,hcoeff]
    exact (hs a).2
  refine ⟨H,fun a => ⟨hcoeff a,hH a⟩,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro e he
  have ht : Tendsto (fun N:ℕ => Real.exp ((ρ-σ)*N)*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_tail_factor hrs).mul_const M
  obtain ⟨N,hN⟩ := (tendsto_order.mp ht).2 (e/3) (by positivity) |>.exists
  let s := frequencySet N
  let W := ∑ m∈s,weight ρ k m
  have hW : 0≤W := Finset.sum_nonneg (fun m _ => (weight_pos ρ k m).le)
  let d := e/(3*(W+1))
  have hd : 0<d := by dsimp only [d]; positivity
  have hfin : ∀ᶠ n in atTop,∀ m∈s,∀ a,dist (f a m) (coefficients (weight σ k) (F n a) m)<d := by
    rw [eventually_all_finset]
    intro m hm
    exact Metric.tendstoUniformly_iff.mp (hf m) d hd
  filter_upwards [hfin] with n hn
  intro a
  let x := radiusOperator hrs.le k (F n a)
  let y := radiusOperator hrs.le k (H a)
  have htailx : ‖mask (s:Set ℤ)ᶜ x‖<e/3 :=
    ((norm_tail_radiusOperator_le hrs.le k N (F n a)).trans
      (mul_le_mul_of_nonneg_left (hM n a) (Real.exp_pos _).le)).trans_lt hN
  have htaily : ‖mask (s:Set ℤ)ᶜ y‖<e/3 :=
    ((norm_tail_radiusOperator_le hrs.le k N (H a)).trans
      (mul_le_mul_of_nonneg_left (hH a) (Real.exp_pos _).le)).trans_lt hN
  have hlow : ‖finiteProjection s (x-y)‖<e/3 := by
    have hp (m : ℤ) : ‖(x-y) m‖=weight ρ k m*‖coefficients (weight σ k) (F n a) m-f a m‖ := by
      rw [← weighted_norm_coefficient (weight_pos ρ k) (x-y) m,
        WienerTimeFourierLimit.coefficients_sub,physical_coefficients_radiusOperator,
        physical_coefficients_radiusOperator,hcoeff]
      rfl
    have hsum : (∑ m∈s,‖(x-y) m‖)≤W*d := by
      simp only [hp]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm,norm_sub_rev] using (hn m hm a).le) (weight_pos ρ k m).le)
    have hWd : W*d<e/3 := by
      have hh : (3*(W+1))*d=e := by dsimp only [d]; exact mul_div_cancel₀ e (by positivity)
      nlinarith only [hh,hd]
    exact ((norm_finiteProjection_le s (x-y)).trans hsum).trans_lt hWd
  have heq : y-x=finiteProjection s (y-x)+(mask (s:Set ℤ)ᶜ y-mask (s:Set ℤ)ᶜ x) := by
    have hxp := mask_compl_add (s:Set ℤ) x
    have hyp := mask_compl_add (s:Set ℤ) y
    have hmask (u : E) : mask (s:Set ℤ) u=finiteProjection s u := by
      rw [finiteProjection_eq_mask]
      rfl
    rw [hmask] at hxp hyp
    have hsub : finiteProjection s (y-x)=finiteProjection s y-finiteProjection s x := map_sub _ _ _
    rw [hsub]
    calc
      y-x=(finiteProjection s y+mask (s:Set ℤ)ᶜ y)-(finiteProjection s x+mask (s:Set ℤ)ᶜ x) :=
        congrArg₂ (fun a b:E => a-b) hyp.symm hxp.symm
      _ = _ := by abel
  rw [dist_eq_norm,heq]
  have hlrev : ‖finiteProjection s (y-x)‖=‖finiteProjection s (x-y)‖ := by
    rw [map_sub,map_sub,norm_sub_rev]
  calc
    _ ≤ ‖finiteProjection s (y-x)‖+(‖mask (s:Set ℤ)ᶜ y‖+‖mask (s:Set ℤ)ᶜ x‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ < e := by rw [hlrev]; linarith only [hlow,htailx,htaily]

end EulerLean.Patch.WienerUniformRadiusLimit
