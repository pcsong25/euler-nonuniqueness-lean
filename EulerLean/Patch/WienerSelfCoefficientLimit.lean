/-
Actual nonlinear self-coefficient convergence on the SAME area chart,
source PDF84-86. A positive-radius second-order state is explicitly
reweighted to the original small radius-zero chart. True summability and
the proved two-term tame difference give continuity of the actual reduced
self remainder. Compactness bounds the genuine limiting state; uniform
strong second-order convergence then gives uniform convergence of ALL
coefficient indices. No nonlinear continuity, forcing, limit derivative
or contour equation is assumed.
-/
import EulerLean.Patch.WienerExteriorCoefficientLimit

noncomputable section
namespace EulerLean.Patch.WienerSelfCoefficientLimit
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerProjections
open WienerGalerkinLimitGeometry ChartAreaNormalRemainder
open scoped Topology
local notation "E" => Space ℤ

theorem reduced_difference_bound {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (x y : E)
    (hx : ‖toBase hρ x‖≤1/64) (hy : ‖toBase hρ y‖≤1/64)
    (hxl : low (toBase hρ x)=0) (hyl : low (toBase hρ y)=0) :
    Summable (fun m => weight 0 1 m*‖(reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ x)-
      reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ y)) m‖) ∧
      wienerNorm 0 1 (reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ x)-
        reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ y))≤
          589824*|ε| *(1+‖x‖+‖y‖)*‖x-y‖ := by
  have hX := second_order_toBase hρ x
  have hY := second_order_toBase hρ y
  have hD := second_order_toBase hρ (x-y)
  rw [map_sub] at hD
  have hD1 : ‖toBase hρ x-toBase hρ y‖≤‖x-y‖ := by
    simpa only [map_sub] using norm_toBase_le hρ (x-y)
  have hN := reduced_difference (by norm_num : (0:ℝ)≤0) ε (toBase hρ x) (toBase hρ y)
    hx hy hxl hyl hX.1 hY.1
  norm_num only [RadialNormalRemainder.phase,Real.exp_zero] at hN
  have hS : ‖toBase hρ x‖+‖toBase hρ y‖≤1 := by linarith only [hx,hy]
  have hD0 : 0≤wienerNorm 0 2 (coefficients (weight 0 1) (toBase hρ x-toBase hρ y)) :=
    tsum_nonneg (fun m => mul_nonneg (weight_pos 0 2 m).le (norm_nonneg _))
  have hleft := (mul_le_mul_of_nonneg_right hS hD0).trans (by simpa only [one_mul] using hD.2)
  have hright := mul_le_mul (add_le_add hX.2 hY.2) hD1 (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum : (‖toBase hρ x‖+‖toBase hρ y‖)*
      wienerNorm 0 2 (coefficients (weight 0 1) (toBase hρ x-toBase hρ y))+
      (wienerNorm 0 2 (coefficients (weight 0 1) (toBase hρ x))+
        wienerNorm 0 2 (coefficients (weight 0 1) (toBase hρ y)))*‖toBase hρ x-toBase hρ y‖≤
        (1+‖x‖+‖y‖)*‖x-y‖ := (add_le_add hleft hright).trans_eq (by ring)
  exact ⟨hN.1,hN.2.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))⟩

theorem norm_coefficient_le {f : ℤ → ℂ}
    (hf : Summable (fun m => weight 0 1 m*‖f m‖)) (m : ℤ) : ‖f m‖≤wienerNorm 0 1 f :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight (by norm_num : (0:ℝ)≤0) 1 m)).trans
    (hf.le_tsum m (fun _ _ => mul_nonneg (weight_pos 0 1 _).le (norm_nonneg _)))

theorem uniform_reduced {α ι : Type*} [TopologicalSpace α] [CompactSpace α]
    {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) {F : ι → α → E} {z : α → E}
    (hzC : Continuous z)
    (hF : ∀ n a,‖toBase hρ (F n a)‖≤1/64 ∧ low (toBase hρ (F n a))=0)
    (hz : ∀ a,‖toBase hρ (z a)‖≤1/64 ∧ low (toBase hρ (z a))=0)
    (hu : TendstoUniformly F z l) :
    TendstoUniformly (fun n (p:α×ℤ) => reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ (F n p.1)) p.2)
      (fun p => reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ (z p.1)) p.2) l := by
  obtain ⟨M₀,hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hzC.continuousOn
  let M := max M₀ 0
  have hM : 0≤M := le_max_right _ _
  have hzM (a : α) : ‖z a‖≤M := (hM₀ a (mem_univ _)).trans (le_max_left _ _)
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  let C := 1+589824*|ε| *(2*M+2)
  have hC : 0<C := by dsimp only [C]; positivity
  let δ := e/C
  have hδ : 0<δ := div_pos he hC
  filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 (by norm_num),
    Metric.tendstoUniformly_iff.mp hu δ hδ] with n hn hδn
  intro p
  have hclose : ‖z p.1-F n p.1‖<δ := by simpa only [dist_eq_norm] using hδn p.1
  have hFn : ‖F n p.1‖≤M+1 := by
    have hd : ‖z p.1-F n p.1‖<1 := by simpa only [dist_eq_norm] using hn p.1
    have hh := norm_add_le (F n p.1-z p.1) (z p.1)
    rw [sub_add_cancel,norm_sub_rev] at hh
    linarith only [hh,hd,hzM p.1]
  have hN := reduced_difference_bound hρ ε (z p.1) (F n p.1)
    (hz p.1).1 (hF n p.1).1 (hz p.1).2 (hF n p.1).2
  have hpoint := (norm_coefficient_le hN.1 p.2).trans hN.2
  have hsum : 1+‖z p.1‖+‖F n p.1‖≤2*M+2 := by linarith only [hzM p.1,hFn]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤589824*|ε|))
    hclose.le (norm_nonneg _) (by positivity : 0≤589824*|ε| *(2*M+2))
  have hEq : C*δ=e := by dsimp only [δ]; exact mul_div_cancel₀ e hC.ne'
  have hlast : 589824*|ε| *(2*M+2)*δ<e := by dsimp only [C] at hEq; nlinarith only [hEq,hδ]
  rw [dist_eq_norm]
  exact (hpoint.trans hb).trans_lt hlast

theorem uniform_diagonal {α ι : Type*} {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ)
    {F : ι → α → E} {z : α → E} (hu : TendstoUniformly F z l) :
    TendstoUniformly (fun n (p:α×ℤ) => diagonal ε (coefficients (weight 0 1) (toBase hρ (F n p.1))) p.2)
      (fun p => diagonal ε (coefficients (weight 0 1) (toBase hρ (z p.1))) p.2) l := by
  have hbound (x y : E) (m : ℤ) :
      ‖diagonal ε (coefficients (weight 0 1) (toBase hρ x)) m-
        diagonal ε (coefficients (weight 0 1) (toBase hρ y)) m‖≤|ε| *‖x-y‖ := by
    have hD := second_order_toBase hρ (x-y)
    have hd := WienerSelfGalerkin.diagonal_weighted 0 ε hD.1
    have hp := (norm_coefficient_le hd.1 m).trans hd.2
    have he : diagonal ε (coefficients (weight 0 1) (toBase hρ x)) m-
        diagonal ε (coefficients (weight 0 1) (toBase hρ y)) m=
          diagonal ε (coefficients (weight 0 1) (toBase hρ (x-y))) m := by
      rw [map_sub]
      simp only [CircularMultiplier.diagonal,WienerTimeFourierLimit.coefficients_sub,Pi.sub_apply,mul_sub]
    rw [he]
    exact hp.trans (mul_le_mul_of_nonneg_left hD.2 (abs_nonneg ε))
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  let δ := e/(1+|ε|)
  have hδ : 0<δ := div_pos he (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ] with n hn
  intro p
  have hh : ‖z p.1-F n p.1‖<δ := by simpa only [dist_eq_norm] using hn p.1
  have heq : (1+|ε|)*δ=e := by dsimp only [δ]; exact mul_div_cancel₀ e (by positivity : 1+|ε|≠0)
  have hp := mul_le_mul_of_nonneg_left hh.le (abs_nonneg ε)
  rw [dist_eq_norm]
  exact (hbound (z p.1) (F n p.1) p.2).trans_lt (by nlinarith only [hp,heq,hδ])

def selfCoefficient {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (m : ℤ) : ℂ :=
  diagonal ε (coefficients (weight 0 1) (toBase hρ g)) m+
    reducedCoefficients (by norm_num : (0:ℝ)≤0) ε (toBase hρ g) m

theorem self_summable {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E)
    (hg : ‖toBase hρ g‖≤1/64) (hgl : low (toBase hρ g)=0) :
    Summable (fun m => weight 0 1 m*‖selfCoefficient hρ ε g m‖) := by
  have hD := WienerSelfGalerkin.diagonal_weighted 0 ε (second_order_toBase hρ g).1
  have hN := reduced_bound (by norm_num : (0:ℝ)≤0) ε (toBase hρ g) hg hgl (second_order_toBase hρ g).1
  exact (WienerLogDifference.weighted_add (weight 0 1) (fun m => (weight_pos 0 1 m).le) _ _ hD.1 hN.1).1

theorem uniform_self {α ι : Type*} [TopologicalSpace α] [CompactSpace α]
    {l : Filter ι} {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) {F : ι → α → E} {z : α → E}
    (hzC : Continuous z)
    (hF : ∀ n a,‖toBase hρ (F n a)‖≤1/64 ∧ low (toBase hρ (F n a))=0)
    (hz : ∀ a,‖toBase hρ (z a)‖≤1/64 ∧ low (toBase hρ (z a))=0)
    (hu : TendstoUniformly F z l) :
    TendstoUniformly (fun n (p:α×ℤ) => selfCoefficient hρ ε (F n p.1) p.2)
      (fun p => selfCoefficient hρ ε (z p.1) p.2) l :=
  (uniform_diagonal hρ ε hu).add (uniform_reduced hρ ε hzC hF hz hu)

end EulerLean.Patch.WienerSelfCoefficientLimit
