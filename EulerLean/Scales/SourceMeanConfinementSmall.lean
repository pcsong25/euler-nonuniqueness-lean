import EulerLean.Scales.SourceErrorSmall

/-!
# Uniform smallness of the actual mean-confinement correction ratio

Source PDF pp.21--24,34: the physical mean-error term is
(d_n/tau_n)*eta_n^2. Dividing by the ORIGINAL macro radius R_n
retains the exact Gamma_n and gives radial exponent11alpha.
All identities use the literal hierarchy definitions, including n=0.

The genuine uniform bound is reduced to the EXISTING SourceErrorSmall
majorant. Fixed coefficients precede ONE threshold, valid at every
larger L and before ALL indices/cutoffs. No mean velocity, trajectory,
nonexit, geometric closure or new scale/data is supplied or claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.SourceMeanConfinementSmall
open Filter
open scoped Topology

/-- The literal physical correction divided by the original macro radius. -/
theorem correction_ratio_circulation (q L:ℝ) (n:ℕ):
    (d q L n/tau q L n)*(eta q L n)^2/R L n=
      Gamma q L n*(eta q L n)^2/(d q L n*R L n):=by
  dsimp only [tau]
  field_simp [(d_pos q L n).ne',(Gamma_pos q L n).ne',(R_pos L n).ne']

/-- Exact source exponent, derived from the actual hierarchy, not a scale oracle. -/
theorem correction_ratio_scale {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    (d q L n/tau q L n)*(eta q L n)^2/R L n=
      (etaStar q L)^2*h L^(beta q-1+2*E q)*R L n^(11*alpha q):=by
  rw [d_eq_exp,tau_eq_exp,eta_eq_exp]
  simp only [etaStar,h,R,div_eq_mul_inv,←Real.exp_neg]
  simp_rw [←Real.exp_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  rw [rho_eq_one_add_two_alpha hq]
  unfold beta
  ring

theorem correction_ratio_le {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ):
    (d q L n/tau q L n)*(eta q L n)^2/R L n≤
      (etaStar q L)^2*h L^(beta q-1+2*E q):=by
  rw [correction_ratio_scale hq]
  exact mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (h_pos L) _).le)
    (ExteriorHierarchySums.radius_power_le_one hL
      (mul_nonneg (by norm_num) (alpha_pos hq).le) n)

/-- Compatibility with the already proved source-error majorant. -/
theorem correction_ratio_le_variance_clock {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ):
    (d q L n/tau q L n)*(eta q L n)^2/R L n≤(eta q L n)^2/tau q L n:=by
  have hH:h L≤1:=by rw [h,Real.exp_le_one_iff];linarith only [hL]
  have hP:d q L n/R L n≤1:=by
    change positionRatio q L n≤1
    rw [positionRatio_eq_rpow hq]
    exact (mul_le_of_le_one_right (h_pos L).le
      (ExteriorHierarchySums.radius_power_le_one hL
        (mul_nonneg (by norm_num) (alpha_pos hq).le) n)).trans hH
  calc
    _ = (d q L n/R L n)*((eta q L n)^2/tau q L n):=by ring
    _ ≤ 1*((eta q L n)^2/tau q L n):=
      mul_le_mul_of_nonneg_right hP (div_nonneg (sq_nonneg _) (tau_pos q L n).le)
    _ = _:=one_mul _

/-- The actual normalized scalar mean-displacement allowance. -/
def cost (q L:ℝ) (n:ℕ) (Cchi Cvar:ℝ):ℝ:=
  (136+8*Cchi)*h L^beta q+
    (33792*Cvar)*((d q L n/tau q L n)*(eta q L n)^2/R L n)

/-- Exact normalization of the original physical displacement coefficient. -/
theorem physical_cost_div_radius (q L Cchi Cvar:ℝ) (n:ℕ):
    ((136+8*Cchi)*h L^beta q*R L n+
      33792*Cvar*(d q L n/tau q L n)*(eta q L n)^2)/R L n=
        cost q L n Cchi Cvar:=by
  dsimp only [cost]
  field_simp [(R_pos L n).ne']

theorem cost_le {q L Cchi Cvar:ℝ} (hq:3≤q) (hL:0≤L)
    (hChi:0≤Cchi) (hVar:0≤Cvar) (n:ℕ):
    cost q L n Cchi Cvar≤((136+8*Cchi)+33792*Cvar)*SourceErrorSmall.cost q L n:=by
  have hy:0≤(eta q L n)^2/tau q L n:=div_nonneg (sq_nonneg _) (tau_pos q L n).le
  have hz:0≤h L^(2*beta q-1)*R L n^(4*alpha q):=
    mul_nonneg (Real.rpow_pos_of_pos (h_pos L) _).le (Real.rpow_pos_of_pos (R_pos L n) _).le
  have hx:0≤h L^beta q:=(Real.rpow_pos_of_pos (h_pos L) _).le
  have hX:h L^beta q≤SourceErrorSmall.cost q L n:=by
    dsimp only [SourceErrorSmall.cost];linarith only [hy,hz]
  have hY:(eta q L n)^2/tau q L n≤SourceErrorSmall.cost q L n:=by
    dsimp only [SourceErrorSmall.cost];linarith only [hx,hz]
  have hh:=add_le_add
    (mul_le_mul_of_nonneg_left hX (by positivity : 0≤136+8*Cchi))
    (mul_le_mul_of_nonneg_left ((correction_ratio_le_variance_clock hq hL n).trans hY)
      (by positivity : 0≤33792*Cvar))
  simpa only [cost,add_mul] using hh

theorem eventually_all_small {q Cchi Cvar δ:ℝ} (hq:3≤q)
    (hChi:0≤Cchi) (hVar:0≤Cvar) (hδ:0<δ):
    ∀ᶠ L:ℝ in atTop,0<L ∧ ∀n:ℕ,cost q L n Cchi Cvar<δ:=by
  have hh:=SourceErrorSmall.eventually_all_small hq
    (by positivity : 0≤(136+8*Cchi)+33792*Cvar) hδ
  filter_upwards [hh] with L hL
  exact ⟨hL.1,fun n=>(cost_le hq hL.1.le hChi hVar n).trans_lt (hL.2 n)⟩

/-- ONE prior threshold works for all larger L, all indices and every finite cutoff. -/
theorem exists_threshold {q Cchi Cvar δ:ℝ} (hq:3≤q)
    (hChi:0≤Cchi) (hVar:0≤Cvar) (hδ:0<δ) (L₀:ℝ):
    ∃Lmin:ℝ,L₀≤Lmin ∧ 0≤Lmin ∧
      ∀L:ℝ,Lmin≤L→∀n:ℕ,cost q L n Cchi Cvar<δ:=by
  obtain ⟨A,hA⟩:=eventually_atTop.mp (eventually_all_small hq hChi hVar hδ)
  refine ⟨max (max L₀ A) 0,(le_max_left _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL n
  exact (hA L ((le_max_right L₀ A).trans ((le_max_left _ _).trans hL))).2 n

end EulerLean.Scales.SourceMeanConfinementSmall
