import EulerLean.Scales.SourceEtaSmall
import EulerLean.Scales.ConcentricMarginParameters

/-!
# One late scale threshold after the outgoing growth constant

Source PDF23,41--42. Fix the outgoing section and its genuine growth
constant FIRST. The literal allowance below and ONE later L threshold
then control ALL eta_n squared and the uniform physical-stage remote
cost320*h^beta. Every larger L retains these numerical conclusions.
Passing this threshold into a prior full one-L factory keeps its outputs.
No actual entry match, flow, phase, clock or geometry is supplied here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.OutgoingPairGrowthGuardSmall
open Filter
open scoped Topology

def allowance (Cstar : ℝ) : ℝ := 1/(16*Cstar)

theorem exists_threshold {q Cstar : ℝ} (hq : 3≤q) (hCstar : 1≤Cstar) (Lbase : ℝ) :
    0<allowance Cstar ∧ allowance Cstar≤1 ∧
    ∃ Llate : ℝ,Lbase≤Llate ∧ 0≤Llate ∧ ∀ L : ℝ,Llate≤L →
      (∀ n : ℕ,(eta q L n)^2<allowance Cstar) ∧
      320*h L^beta q≤allowance Cstar ∧
      ∀ err : ℝ,err≤allowance Cstar → Cstar*(err+320*h L^beta q)≤1/8 := by
  have hC : 0<Cstar := lt_of_lt_of_le zero_lt_one hCstar
  have hDen : 0<16*Cstar := mul_pos (by norm_num) hC
  have hAllowance : 0<allowance Cstar := one_div_pos.mpr hDen
  have hDenOne : 1≤16*Cstar :=
    (by norm_num : (1:ℝ)≤16).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hCstar (by norm_num : (0:ℝ)≤16))
  have hAllowanceOne : allowance Cstar≤1 := (div_le_one hDen).mpr hDenOne
  obtain ⟨Lη,hLη,hLη0,hEta⟩ := SourceEtaSmall.exists_threshold hq hAllowance Lbase
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (ConcentricMarginParameters.eventually_margin hAllowance (640:ℝ))
  refine ⟨hAllowance,hAllowanceOne,max Lη A,hLη.trans (le_max_left _ _),
    hLη0.trans (le_max_left _ _),?_⟩
  intro L hL
  have hLηL : Lη≤L := (le_max_left Lη A).trans hL
  have hL0 : 0≤L := hLη0.trans hLηL
  have hh : h L≤1 := by rw [h,Real.exp_le_one_iff];exact neg_nonpos.mpr hL0
  have hPower : h L^beta q≤h L :=
    Real.rpow_le_self_of_le_one (h_pos L).le hh (one_lt_beta hq).le
  have hClock : 320*h L^beta q≤allowance Cstar := by
    calc
      _≤320*h L := mul_le_mul_of_nonneg_left hPower (by norm_num)
      _=h L*640/2 := by ring
      _≤allowance Cstar := hA L ((le_max_right Lη A).trans hL)
  refine ⟨?_,hClock,?_⟩
  · intro n
    have hη := hEta L hLηL n
    calc
      (eta q L n)^2=eta q L n*eta q L n := pow_two _
      _≤eta q L n*1 := mul_le_mul_of_nonneg_left hη.2.2.le hη.1.le
      _=eta q L n := mul_one _
      _<allowance Cstar := hη.2.1
  · intro err hErr
    calc
      _≤Cstar*(allowance Cstar+allowance Cstar) :=
        mul_le_mul_of_nonneg_left (add_le_add hErr hClock) hC.le
      _=1/8 := by dsimp only [allowance];field_simp [hC.ne'];ring

end EulerLean.Scales.OutgoingPairGrowthGuardSmall
