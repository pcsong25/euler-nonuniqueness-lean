/-
A genuine bounded Lipschitz extension of a finite-state local ODE field.
The scalar cutoff is the literal clipped affine distance, equals one on
the inner closed ball and zero off the outer ball. Only actual bounds
and spatial Lipschitzness of the original field on that outer ball are
used. No regularity outside it or extended-flow agreement is assumed.
This is a calculus ingredient for source PDF86 finite Galerkin continuation;
physical agreement throughout a target interval must still be proved.
-/
import EulerLean.Patch.WienerGalerkinCurveRegularity

noncomputable section
namespace EulerLean.Patch.FiniteODECutoff
open Set Filter Metric
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cutoff (a : E) (δ : ℝ) (x : E) : ℝ := max 0 (min 1 (2-dist x a/δ))
def extension (a : E) (δ : ℝ) (F : ℝ → E → E) (t : ℝ) (x : E) : E := cutoff a δ x • F t x

omit [NormedSpace ℝ E] in
theorem cutoff_nonneg (a : E) (δ : ℝ) (x : E) : 0≤cutoff a δ x := le_max_left _ _
omit [NormedSpace ℝ E] in
theorem cutoff_le_one (a : E) (δ : ℝ) (x : E) : cutoff a δ x≤1 :=
  max_le (by norm_num) (min_le_left _ _)

omit [NormedSpace ℝ E] in
theorem cutoff_one {a x : E} {δ : ℝ} (hδ : 0<δ) (hx : dist x a≤δ) : cutoff a δ x=1 := by
  have hh := (div_le_one hδ).mpr hx
  rw [cutoff,min_eq_left (by linarith only [hh]),max_eq_right (by norm_num : (0:ℝ)≤1)]

omit [NormedSpace ℝ E] in
theorem cutoff_zero {a x : E} {δ : ℝ} (hδ : 0<δ) (hx : 2*δ≤dist x a) : cutoff a δ x=0 := by
  have hh : (2:ℝ)≤dist x a/δ := (le_div_iff₀ hδ).mpr hx
  exact max_eq_left ((min_le_right 1 _).trans (by linarith only [hh]))

omit [NormedSpace ℝ E] in
theorem lipschitz_cutoff {δ : ℝ} (hδ : 0<δ) (a : E) :
    LipschitzWith (δ⁻¹).toNNReal (cutoff a δ) := by
  have ha : LipschitzWith (δ⁻¹).toNNReal (fun x:E => 2-dist x a/δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show (2-dist x a/δ)-(2-dist y a/δ)= -(dist x a-dist y a)/δ by ring,
      abs_div,abs_neg,abs_of_pos hδ,Real.coe_toNNReal _ (inv_pos.mpr hδ).le]
    calc
      _ ≤ dist x y/δ := div_le_div_of_nonneg_right (abs_dist_sub_le x y a) hδ.le
      _ = _ := by ring
  exact (ha.const_min 1).const_max 0

theorem extension_eq {a : E} {δ : ℝ} (hδ : 0<δ) {F : ℝ → E → E} {t : ℝ} {x : E}
    (hx : x∈closedBall a δ) : extension a δ F t x=F t x := by
  rw [extension,cutoff_one hδ (mem_closedBall.mp hx),one_smul]

theorem extension_zero {a : E} {δ : ℝ} (hδ : 0<δ) {F : ℝ → E → E} {t : ℝ} {x : E}
    (hx : x∉closedBall a (2*δ)) : extension a δ F t x=0 := by
  rw [extension,cutoff_zero hδ (not_le.mp (mt mem_closedBall.mpr hx)).le,zero_smul]

theorem bound_extension {a : E} {δ : ℝ} (hδ : 0<δ) {F : ℝ → E → E} {t : ℝ} {B : ℝ≥0}
    (hB : ∀ x∈closedBall a (2*δ),‖F t x‖≤B) (x : E) : ‖extension a δ F t x‖≤B := by
  by_cases hx : x∈closedBall a (2*δ)
  · rw [extension,norm_smul,Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_left (hB x hx) (cutoff_nonneg _ _ _)).trans
      (mul_le_of_le_one_left B.coe_nonneg (cutoff_le_one _ _ _))
  · rw [extension_zero hδ hx,norm_zero]
    exact B.coe_nonneg

theorem lipschitz_extension {a : E} {δ : ℝ} (hδ : 0<δ) {F : ℝ → E → E} {t : ℝ} {K B : ℝ≥0}
    (hF : LipschitzOnWith K (F t) (closedBall a (2*δ)))
    (hB : ∀ x∈closedBall a (2*δ),‖F t x‖≤B) :
    LipschitzWith (K+B*(δ⁻¹).toNNReal) (extension a δ F t) := by
  have hχ := lipschitz_cutoff hδ a
  have hsingle (x y : E) (hx : x∈closedBall a (2*δ)) (hy : y∉closedBall a (2*δ)) :
      ‖extension a δ F t x-extension a δ F t y‖≤(K+B*(δ⁻¹).toNNReal:ℝ≥0)*dist x y := by
    have hzero : cutoff a δ y=0 := cutoff_zero hδ (not_le.mp (mt mem_closedBall.mpr hy)).le
    have hdiff := hχ.dist_le_mul x y
    rw [Real.dist_eq,hzero,sub_zero,abs_of_nonneg (cutoff_nonneg _ _ _)] at hdiff
    rw [extension_zero hδ hy,sub_zero,extension,norm_smul,Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
    have hb := mul_le_mul hdiff (hB x hx) (norm_nonneg _) (by positivity : (0:ℝ)≤(δ⁻¹).toNNReal*dist x y)
    have hk : 0≤(K:ℝ)*dist x y := mul_nonneg K.coe_nonneg dist_nonneg
    push_cast
    nlinarith only [hb,hk]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  by_cases hx : x∈closedBall a (2*δ)
  · by_cases hy : y∈closedBall a (2*δ)
    · have he : extension a δ F t x-extension a δ F t y=
          cutoff a δ x • (F t x-F t y)+(cutoff a δ x-cutoff a δ y) • F t y := by
        simp only [extension,smul_sub,sub_smul]
        module
      rw [he]
      have hp := norm_add_le (cutoff a δ x • (F t x-F t y)) ((cutoff a δ x-cutoff a δ y) • F t y)
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg _ _ _)] at hp
      have hfk := hF.dist_le_mul x hx y hy
      rw [dist_eq_norm] at hfk
      have hχk := hχ.dist_le_mul x y
      rw [Real.dist_eq] at hχk
      have hleft := mul_le_mul (cutoff_le_one a δ x) hfk (norm_nonneg _)
        (by norm_num : (0:ℝ)≤1)
      have hright := mul_le_mul hχk (hB y hy) (norm_nonneg _)
        (by positivity : (0:ℝ)≤((δ⁻¹).toNNReal:ℝ)*dist x y)
      push_cast
      nlinarith only [hp,hleft,hright]
    · exact hsingle x y hx hy
  · by_cases hy : y∈closedBall a (2*δ)
    · simpa only [norm_sub_rev,dist_comm] using hsingle y x hy hx
    · rw [extension_zero hδ hx,extension_zero hδ hy,sub_self,norm_zero]
      positivity

theorem continuousOn_extension_time {a : E} {δ : ℝ} (hδ : 0<δ) {F : ℝ → E → E} {J : Set ℝ}
    (hF : ∀ x∈closedBall a (2*δ),ContinuousOn (fun t => F t x) J) (x : E) :
    ContinuousOn (fun t => extension a δ F t x) J := by
  by_cases hx : x∈closedBall a (2*δ)
  · exact (hF x hx).const_smul _
  · have he : (fun t => extension a δ F t x)=fun _ => (0:E) := funext (fun _ => extension_zero hδ hx)
    rw [he]
    exact continuousOn_const


theorem exists_bounded_curve [CompleteSpace E] {F : ℝ → E → E} {T : ℝ} (hT : 0≤T)
    (K B : ℝ≥0) (hLip : ∀ t∈Icc (-1:ℝ) (T+1),LipschitzWith K (F t))
    (hC : ∀ x:E,ContinuousOn (fun t => F t x) (Icc (-1:ℝ) (T+1)))
    (hB : ∀ t∈Icc (-1:ℝ) (T+1),∀ x:E,‖F t x‖≤B) (x₀ : E) :
    ∃ γ : ℝ → E,γ 0=x₀ ∧ ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) ∧
      ∀ t∈Ioo (-1:ℝ) (T+1),HasDerivAt γ (F t (γ t)) t := by
  let tb : Icc (-1:ℝ) (T+1) := ⟨0,by constructor <;> linarith only [hT]⟩
  let a : ℝ≥0 := ⟨(B:ℝ)*(T+1)+1,by positivity⟩
  have hPL : IsPicardLindelof F tb x₀ a 0 B K := by
    refine ⟨fun t ht => (hLip t ht).lipschitzOnWith,fun x _ => hC x,fun t ht x _ => hB t ht x,?_⟩
    change (B:ℝ)*max ((T+1)-0) (0-(-1))≤((B:ℝ)*(T+1)+1)-0
    simp only [sub_zero,sub_neg_eq_add,zero_add]
    rw [max_eq_left (by linarith only [hT] : (1:ℝ)≤T+1)]
    linarith
  obtain ⟨γ,hγ₀,hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd (t : ℝ) (ht : t∈Ioo (-1:ℝ) (T+1)) : HasDerivAt γ (F t (γ t)) t :=
    (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hc : ContDiffOn ℝ 1 γ (Ioo (-1:ℝ) (T+1)) := by
    apply WienerGalerkinCurveRegularity.contDiffOn_of_actual_ode isOpen_Ioo
      (D:=univ) (K:=K) (fun t ht => (hLip t (Ioo_subset_Icc_self ht)).lipschitzOnWith)
      (fun x _ => (hC x).mono Ioo_subset_Icc_self) (fun _ _ => mem_univ _) hd
  exact ⟨γ,hγ₀,hc,hd⟩

end EulerLean.Patch.FiniteODECutoff
