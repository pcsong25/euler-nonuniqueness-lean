import EulerLean.Scales.UniformMargins

/-!
# One index-independent core threshold after all technical constants

Source PDF pp.21--24,34--35. The actual eta_n=etaStar*d_n^E satisfies
eta_n<=etaStar on nonnegative L, and etaStar tends to zero. A SINGLE
prior-L threshold therefore makes ALL eta_n smaller than ANY already
chosen positive technical eta0, before every cutoff/history/time.
Calling the existing full budget/margin producer with max(oldPrior,this
threshold) retains ALL its conclusions without a new choice per index,
an eta-smallness oracle, a changed clock, or a reset elapsed age.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.SourceEtaSmall
open Filter
open scoped Topology

theorem eta_le_etaStar {q L : ℝ} (hq : 3≤q) (hL : 0≤L) (n : ℕ) :
    eta q L n≤etaStar q L := by
  rw [eta]
  exact mul_le_of_le_one_right (etaStar_pos q L).le
    (Real.rpow_le_one (d_pos q L n).le (d_le_one hq hL n) (E_pos hq).le)

theorem etaStar_tendsto {q : ℝ} (hq : 3≤q) :
    Tendsto (etaStar q) atTop (𝓝 0) := by
  have hM : 0<M q:=lt_trans (by norm_num) (ten_lt_M hq)
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hM)).mpr tendsto_id)

theorem eventually_all_small {q η₀ : ℝ} (hq : 3≤q) (hη₀ : 0<η₀) :
    ∀ᶠ L:ℝ in atTop,0<L ∧ ∀ n:ℕ,0<eta q L n ∧ eta q L n<η₀ ∧ eta q L n<1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (etaStar_tendsto hq).eventually (gt_mem_nhds (lt_min hη₀ (by norm_num : (0:ℝ)<1)))] with L hL hSmall
  refine ⟨hL,fun n=>⟨eta_pos q L n,?_,?_⟩⟩
  · exact (eta_le_etaStar hq hL.le n).trans_lt (hSmall.trans_le (min_le_left _ _))
  · exact (eta_le_etaStar hq hL.le n).trans_lt (hSmall.trans_le (min_le_right _ _))

theorem exists_threshold {q η₀ : ℝ} (hq : 3≤q) (hη₀ : 0<η₀) (L₀:ℝ) :
    ∃ Lη:ℝ,L₀≤Lη ∧ 0≤Lη ∧ ∀ L:ℝ,Lη≤L →
      ∀ n:ℕ,0<eta q L n ∧ eta q L n<η₀ ∧ eta q L n<1 := by
  obtain ⟨A,hA⟩:=eventually_atTop.mp (eventually_all_small hq hη₀)
  refine ⟨max (max L₀ A) 0,(le_max_left _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL
  exact (hA L ((le_max_right L₀ A).trans ((le_max_left _ _).trans hL))).2

end EulerLean.Scales.SourceEtaSmall
