import EulerLean.Patch.MaterialReceiverSectionPhase
import EulerLean.Vortex.ReceiverPhaseSubinterval
import EulerLean.Scales.HierarchyNeutralTailClock

/-! Elimination of the two physical section times in (6.16), including
the distinct initial step. All errors are on the original angular
parameter. No inverse of an adjacent clock ratio enters the estimate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverPhaseRecursion
open Set Vortex SignedCoefficient Scales ReceiverShootingPhaseInterval

/-- Coefficient of the old angle in the noninitial step of (6.16). -/
def alphaPhase (r rPrev : ℝ) : ℝ := r*(1+rPrev)/(1+r)

/-- Coefficient of the logarithm of the signed response. -/
def logPhase (rPrev : ℝ) : ℝ := (1+rPrev)/lambda

theorem coefficients {r rPrev : ℝ} (hr : 0≤r) (hr₁ : r≤1) (hp : 0≤rPrev) (hp₁ : rPrev≤1) :
    0≤alphaPhase r rPrev ∧ alphaPhase r rPrev≤1 ∧ 1/lambda≤logPhase rPrev := by
  have hd : 0<1+r := by linarith
  refine ⟨div_nonneg (mul_nonneg hr (by linarith)) hd.le,(div_le_iff₀ hd).mpr ?_,
    div_le_div_of_nonneg_right (by linarith) lambda_pos.le⟩
  have hmul := mul_le_mul_of_nonneg_left hp₁ hr
  nlinarith only [hmul,hr₁]

theorem original_ratios {q L : ℝ} (hq : 3≤q) (hL : 0≤L) (n : ℕ) :
    0≤timeRatio q L n ∧ timeRatio q L n≤1 := by
  exact ⟨(timeRatio_pos q L n).le,(div_le_one (tau_pos q L n)).mpr (HierarchyNeutralTailClock.tau_le hq hL (Nat.le_succ n))⟩

/-- The source timing and direction laws evaluated at one original
parameter imply the absolute error in (6.16). The initial and previous
angles and times in this statement are all absolute real lifts. -/
theorem eliminate {r rPrev ψ ψPrev sOut sFine A APrev T₀ errTime errAngle : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (hp : 0≤rPrev) (hp₁ : rPrev≤1)
    (hFine : |ψ-(A-(1+r)*sFine)|≤errAngle)
    (hTime : |sOut-(r*sFine+T₀-(1/lambda)*Real.log (H ψ))|≤errTime)
    (hPrev : |ψPrev-(APrev-(1+rPrev)*sOut)|≤errAngle) :
    let α := alphaPhase r rPrev
    let c := logPhase rPrev
    |ψPrev-(APrev-α*A-(1+rPrev)*T₀+α*ψ+c*Real.log (H ψ))|≤2*errAngle+2*errTime := by
  let α := alphaPhase r rPrev
  have hα := coefficients hr hr₁ hp hp₁
  have hαeq : α*(1+r)=r*(1+rPrev) := div_mul_cancel₀ _ (by linarith only [hr] : 1+r≠0)
  let e₁ := ψ-(A-(1+r)*sFine)
  let et := sOut-(r*sFine+T₀-(1/lambda)*Real.log (H ψ))
  let e₂ := ψPrev-(APrev-(1+rPrev)*sOut)
  have hEq : ψPrev-(APrev-α*A-(1+rPrev)*T₀+α*ψ+logPhase rPrev*Real.log (H ψ))=
      (e₂-α*e₁)-(1+rPrev)*et := by
    dsimp only [e₁,e₂,et,logPhase]
    linear_combination sFine*hαeq
  have hE₁ : |α*e₁|≤errAngle := by
    rw [abs_mul,abs_of_nonneg hα.1]
    exact (mul_le_of_le_one_left (abs_nonneg e₁) hα.2.1).trans hFine
  have hEt : |(1+rPrev)*et|≤2*errTime := by
    rw [abs_mul,abs_of_nonneg (by linarith only [hp] : 0≤1+rPrev)]
    exact mul_le_mul (by linarith only [hp₁]) hTime (abs_nonneg _) (by norm_num)
  dsimp only
  change |ψPrev-(APrev-α*A-(1+rPrev)*T₀+α*ψ+logPhase rPrev*Real.log (H ψ))|≤_
  rw [hEq]
  have hh := (abs_sub _ _).trans (add_le_add (abs_sub e₂ (α*e₁)) hEt)
  linarith only [hh,hE₁,hPrev]

/-- At the first step, the finest absolute section time is zero, and the
coefficient of the preceding angle is zero. -/
theorem from_finest {rPrev ψ ψPrev sOut APrev T₀ errTime errAngle : ℝ}
    (hp : 0≤rPrev) (hp₁ : rPrev≤1)
    (hTime : |sOut-(T₀-(1/lambda)*Real.log (H ψ))|≤errTime)
    (hPrev : |ψPrev-(APrev-(1+rPrev)*sOut)|≤errAngle) :
    |ψPrev-(APrev-(1+rPrev)*T₀+logPhase rPrev*Real.log (H ψ))|≤errAngle+2*errTime := by
  let et := sOut-(T₀-(1/lambda)*Real.log (H ψ))
  let e₂ := ψPrev-(APrev-(1+rPrev)*sOut)
  have hEt : |(1+rPrev)*et|≤2*errTime := by
    rw [abs_mul,abs_of_nonneg (by linarith only [hp] : 0≤1+rPrev)]
    exact mul_le_mul (by linarith only [hp₁]) hTime (abs_nonneg _) (by norm_num)
  have he : ψPrev-(APrev-(1+rPrev)*T₀+logPhase rPrev*Real.log (H ψ))=e₂-(1+rPrev)*et := by
    dsimp only [e₂,et,logPhase];ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hPrev hEt)

/-- A continuous next angle with the recurrence on the current original
interval covers a full translated shooting interval there. The integer
of the previous window is absorbed in its one constant offset. -/
theorem restrict_original {a b B α c : ℝ} {m : ℤ} (angle next : ℝ→ℝ)
    (hab : a≤b) (hn : ContinuousOn next (Icc a b)) (hα : 0≤α) (hc : 1/lambda≤c)
    (ha : angle a=psiMinus+(m:ℝ)*Real.pi) (hb : angle b=psiPlus+(m:ℝ)*Real.pi)
    (hLaw : ∀ x∈Icc a b,|next x-(B+α*angle x+c*Real.log (H (angle x)))|≤1/8) :
    ∃ m' : ℤ,∃ a' b' : ℝ,a≤a' ∧ a'<b' ∧ b'≤b ∧
      next a'=psiMinus+(m':ℝ)*Real.pi ∧ next b'=psiPlus+(m':ℝ)*Real.pi ∧
      next '' Icc a' b'=Icc (psiMinus+(m':ℝ)*Real.pi) (psiPlus+(m':ℝ)*Real.pi) := by
  let C := B+α*((m:ℝ)*Real.pi)
  have hEndpoint (x p : ℝ) (hx:x∈Icc a b) (he:angle x=p+(m:ℝ)*Real.pi) :
      |next x-(C+α*p+c*Real.log (H p))|≤1/8 := by
    have hh := hLaw x hx
    have hH : H (angle x)=H p := he ▸ (MaterialReceiverSectionPhase.coefficient_periodic.int_mul m p)
    rw [hH,he] at hh
    convert hh using 1
    dsimp only [C]
    ring_nf
  exact (ReceiverPhaseSubinterval.of_endpoint_law next hab hn hα hc
    (hEndpoint a psiMinus (left_mem_Icc.mpr hab) ha) (hEndpoint b psiPlus (right_mem_Icc.mpr hab) hb)).2

end EulerLean.Patch.OriginalReceiverPhaseRecursion
