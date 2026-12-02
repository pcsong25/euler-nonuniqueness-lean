import EulerLean.Scales.ReferenceBoxSmall

/-!
# One prior-L threshold for the actual centered arc remainder

Frozen source PDF p.60, Lemma5.8: the centered remote variation and
variance errors have the actual clock factors tau*h^beta and eta_n^2.
The selected normalized Hessian cap is 256*h^3. Fixed arc geometry and
an already chosen provisional variance coefficient determine ONE scalar
coefficient BEFORE L, all indices and all cutoffs. Existing reference-box
majorants give uniform decay, without a new clock or phase choice.
No Euler geometry, improved concentration, nonexit or crossing is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.SourceArcErrorSmall
open Filter
open scoped Topology

def errorBound (q L cstar Cstar Cvar : ℝ) (n : ℕ) : ℝ :=
  128*Cstar*tau q L n*h L^beta q+
    2*(1024/(2*cstar)^3+256*(h L)^3)*Cvar*(eta q L n)^2

def coefficient (cstar Cstar Cvar : ℝ) : ℝ :=
  128*Cstar+2*(1024/(2*cstar)^3+256)*Cvar

theorem errorBound_le_width {q L cstar Cstar Cvar : ℝ}
    (hL : 0≤L) (hc : 0<cstar) (hC : 0≤Cstar) (hVar : 0≤Cvar) (n : ℕ) :
    errorBound q L cstar Cstar Cvar n≤
      coefficient cstar Cstar Cvar*ReferenceBox.width q L n := by
  have hh : h L≤1 := by rw [h,Real.exp_le_one_iff];linarith only [hL]
  have hCube : (h L)^3≤1 := pow_le_one₀ (h_pos L).le hh
  have hEta : 0≤(eta q L n)^2 := sq_nonneg _
  have hClock : 0≤tau q L n*h L^beta q :=
    mul_nonneg (tau_pos q L n).le (Real.rpow_pos_of_pos (h_pos L) _).le
  have hA : 0≤128*Cstar := by positivity
  have hB : 0≤2*(1024/(2*cstar)^3+256)*Cvar := by positivity
  have hVarCap : 2*(1024/(2*cstar)^3+256*(h L)^3)*Cvar*(eta q L n)^2≤
      2*(1024/(2*cstar)^3+256)*Cvar*(eta q L n)^2 := by
    apply mul_le_mul_of_nonneg_right _ hEta
    apply mul_le_mul_of_nonneg_right _ hVar
    linarith only [hCube]
  dsimp only [errorBound,coefficient,ReferenceBox.width]
  nlinarith only [hVarCap,mul_nonneg hA hEta,mul_nonneg hB hClock]

theorem eventually_all_small {q cstar Cstar Cvar ε : ℝ} (hq : 3≤q)
    (hc : 0<cstar) (hC : 0≤Cstar) (hVar : 0≤Cvar) (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop,0<L ∧ ∀ n : ℕ,errorBound q L cstar Cstar Cvar n<ε := by
  have hCoeff : 0≤coefficient cstar Cstar Cvar := by
    dsimp only [coefficient];positivity
  filter_upwards [ReferenceBox.eventually_all_small hq hCoeff hε] with L hSmall
  exact ⟨hSmall.1,fun n=>(errorBound_le_width hSmall.1.le hc hC hVar n).trans_lt (hSmall.2 n)⟩

theorem exists_threshold {q cstar Cstar Cvar ε : ℝ} (hq : 3≤q)
    (hc : 0<cstar) (hC : 0≤Cstar) (hVar : 0≤Cvar) (hε : 0<ε) (L₀ : ℝ) :
    ∃ Larc : ℝ,L₀≤Larc ∧ 0≤Larc ∧ ∀ L : ℝ,Larc≤L →
      ∀ n : ℕ,errorBound q L cstar Cstar Cvar n<ε := by
  obtain ⟨A,hA⟩:=eventually_atTop.mp (eventually_all_small hq hc hC hVar hε)
  refine ⟨max (max L₀ A) 0,(le_max_left _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL
  exact (hA L ((le_max_right L₀ A).trans ((le_max_left _ _).trans hL))).2

end EulerLean.Scales.SourceArcErrorSmall
