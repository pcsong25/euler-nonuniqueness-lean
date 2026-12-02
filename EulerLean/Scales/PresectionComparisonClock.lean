import EulerLean.Scales.PresectionTailWeights
import EulerLean.Scales.ReceiverComparisonMargins
import EulerLean.Scales.SourceComparisonShortClock
import EulerLean.Foundation.ContinuousIntegratedGronwall

/-! Printed p. 55. The inherited receiver error is integrated from
physical zero on the short preliminary clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.PresectionComparisonClock
open Set Filter MeasureTheory
open scoped Topology

/-- Deep quadrupole and Hessian-weighted dipole ratios in receiver units. -/
def deep (q L : ℝ) (n : ℕ) : ℝ :=
  let G := radialRatio L (n+1)^(2*nu q)
  G+(positionRatio q L n)^2*(radialRatio L n^(nu q-3)*G)

/-- Normalized forcing majorant on the preliminary interval. -/
def source (q L : ℝ) (n : ℕ) (s : ℝ) : ℝ := timeRatio q L n+deep q L n*(1+s)

/-- Integrated normalized source, including the true component variance cost. -/
def accumulated (q L : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  timeRatio q L n*s+deep q L n*(s+s^2)+(eta q L n)^2/epsilon q L n*s

theorem deep_nonneg (q L : ℝ) (n : ℕ) : 0 ≤ deep q L n := by
  have hG := Real.rpow_pos_of_pos (radialRatio_pos L (n+1)) (2*nu q)
  have hH := Real.rpow_pos_of_pos (radialRatio_pos L n) (nu q-3)
  dsimp only [deep]
  positivity

/-- Paying the quiet dipole's quadratic age costs at most the
adjacent time ratio throughout a preliminary interval of length one. -/
theorem position_sq_le_ratio {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    (positionRatio q L n)^2 ≤ timeRatio q L n := by
  rw [positionRatio_eq_exp hq,timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul,pow_two,←Real.exp_add,Real.exp_le_exp]
  have hα := alpha_pos hq
  have hα1 := alpha_le_one_div_twenty_eight hq
  have hs := mul_nonneg hα.le (sq_nonneg ((n:ℝ)-1/4))
  have h : alpha q*(2*(n:ℝ)+1) ≤ 2*(1+2*alpha q*(n:ℝ)^2) := by nlinarith only [hα1,hs]
  calc
    _ = -L*(2*(1+2*alpha q*(n:ℝ)^2)) := by ring
    _ ≤ -L*(alpha q*(2*(n:ℝ)+1)) := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hL)
    _ = _ := by ring

/-- Dominate the two triggered physical prices and the quiet neutral
tail price on the original short clock. The deep dipole retains its
factor p_n squared. -/
theorem prices {q L s : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) :
    let r := timeRatio q L n
    let r' := tau q L (n+2)/tau q L n
    let p := positionRatio q L n
    let G := radialRatio L (n+1)^(2*nu q)
    let H := radialRatio L n^(nu q-3)*G
    p^2*(r*s+2*H*(r'*s+s^2)) ≤ 4*source q L n s ∧
    r+2*G*(r'+s) ≤ 2*source q L n s ∧
    p^2*(r*s+s^2) ≤ 2*r ∧ r ≤ source q L n s := by
  dsimp only
  let p := positionRatio q L n
  let G := radialRatio L (n+1)^(2*nu q)
  let H := radialRatio L n^(nu q-3)*G
  let r := timeRatio q L n
  let r' := tau q L (n+2)/tau q L n
  have hp : 0 ≤ p^2 := sq_nonneg _
  have hp1 : p^2 ≤ 1 := pow_le_one₀ (positionRatio_pos q L n).le ((positionRatio_le_one_eighth hq hL n).trans (by norm_num))
  have hr : 0 ≤ r := (timeRatio_pos q L n).le
  have hτ := tau_pos q L n
  have hL₀ := L_pos_of_log_eight_le hL
  have hr1 : r ≤ 1 := (div_le_one hτ).mpr (HierarchyNeutralTailClock.tau_le hq hL₀.le (Nat.le_succ n))
  have hr'1 : r' ≤ 1 := (div_le_one hτ).mpr (HierarchyNeutralTailClock.tau_le hq hL₀.le (by omega : n ≤ n+2))
  have hg : 0 ≤ G := (Real.rpow_pos_of_pos (radialRatio_pos L (n+1)) _).le
  have hH : 0 ≤ H := mul_nonneg (Real.rpow_pos_of_pos (radialRatio_pos L n) _).le hg
  have hpH : 0 ≤ p^2*H := mul_nonneg hp hH
  have hs2 : s^2 ≤ s := by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hr's : r'*s ≤ s := mul_le_of_le_one_left hs.1 hr'1
  have hD : r'*s+s^2 ≤ 2*(1+s) := by linarith only [hr's,hs2]
  have hPs : p^2*(r*s) ≤ r := (mul_le_of_le_one_left (mul_nonneg hr hs.1) hp1).trans (mul_le_of_le_one_right hr hs.2)
  have hIH := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*(p^2*H) by positivity)
  have hG1 := mul_le_mul_of_nonneg_left (add_le_add_right hr'1 s) (show 0 ≤ 2*G by positivity)
  have hgAge := mul_nonneg hg (show 0 ≤ 1+s by linarith only [hs.1])
  have hHAge := mul_nonneg hpH (show 0 ≤ 1+s by linarith only [hs.1])
  have hQ : r*s+s^2 ≤ 2 := by linarith only [mul_le_one₀ hr1 hs.1 hs.2,hs2,hs.2]
  have hQR := mul_le_mul_of_nonneg_right (position_sq_le_ratio hq hL₀.le n) (by norm_num : (0:ℝ) ≤ 2)
  change p^2*(r*s+2*H*(r'*s+s^2)) ≤ 4*(r+(G+p^2*H)*(1+s)) ∧
    r+2*G*(r'+s) ≤ 2*(r+(G+p^2*H)*(1+s)) ∧ p^2*(r*s+s^2) ≤ 2*r ∧ r ≤ r+(G+p^2*H)*(1+s)
  refine ⟨?_,?_,(mul_le_mul_of_nonneg_left hQ hp).trans (hQR.trans_eq (mul_comm _ _)),?_⟩
  · nlinarith only [hPs,hIH,hgAge,hr]
  · nlinarith only [hG1,hHAge,hr]
  · nlinarith only [hgAge,hHAge]

/-- Integral Gronwall on the preliminary interval starting at physical
zero. The exponential retains its actual short age. -/
theorem subsolution {q L U C : ℝ} (hL : 0 < L) (hU : 0 ≤ U) (hC : 0 ≤ C) (n : ℕ)
    (W : ℝ → ℝ) (hW : ContinuousOn W (Icc 0 U)) (h₀ : W 0=0)
    (hEq : ∀ s ∈ Icc (0:ℝ) U, W s ≤ ∫ w in 0..s,
      C*W w+C*(epsilon q L n*source q L n w+(eta q L n)^2)) :
    ∀ s ∈ Icc (0:ℝ) U, W s/epsilon q L n ≤ C*Real.exp (C*s)*accumulated q L n s := by
  let ε := epsilon q L n
  let f := fun s => C*(ε*source q L n s+(eta q L n)^2)
  have hε : 0 < ε := epsilon_pos hL q n
  have hr := (timeRatio_pos q L n).le
  have hd := deep_nonneg q L n
  have hf : Continuous f := by dsimp only [f,source]; fun_prop
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 ≤ source q L n s := add_nonneg hr (mul_nonneg hd (by linarith))
  have hf0 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc 0 U)), 0 ≤ f s :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => mul_nonneg hC (add_nonneg (mul_nonneg hε.le (hp s hs.1)) (sq_nonneg _))
  have hG := ContinuousIntegratedGronwall.bound hU hC hW (hf.intervalIntegrable 0 U) hf0
    (fun s hs => by simpa only [h₀,zero_add] using hEq s hs)
  intro s hs
  have h := hG s hs
  simp only [h₀,zero_add] at h
  have hBound := intervalIntegral.integral_mono_on hs.1 (hf.intervalIntegrable (μ:=volume) 0 s) intervalIntegrable_const
    (g:=fun _ => f s) (fun w hw => mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw.2) hd)) hε.le) le_rfl) hC)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hBound
  apply (div_le_iff₀ hε).mpr
  refine h.trans ((mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le).trans_eq ?_)
  dsimp only [f,ε,source,accumulated]
  field_simp [(epsilon_pos hL q n).ne']

/-- Every finite schedule makes the normalized inherited price small,
and its homogeneous factor tends uniformly to one with the same L. -/
theorem uniformly_small {q Csched C tol : ℝ} (hq : 3 ≤ q) (hCs : 0 ≤ Csched)
    (hC : 0 ≤ C) (htol : 0 < tol) : ∀ᶠ L : ℝ in atTop, ∀ (n N : ℕ) (te : ℝ), 0 ≤ te →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N, tau q L j*(1+ell q L j)) →
    let s := te/tau q L n
    s < 1 ∧ 1 ≤ Real.exp (C*s) ∧ Real.exp (C*s) < 1+tol ∧
    C*Real.exp (C*s)*accumulated q L n s ≤ tol := by
  let A := 6*(C+1)*Real.exp C
  let b := min 1 (min (tol/A) (Real.log (1+tol)/(C+1)))
  have hc : 0 < C+1 := by positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hLog : 0 < Real.log (1+tol) := Real.log_pos (by linarith)
  have hb : 0 < b := lt_min zero_lt_one (lt_min (div_pos htol hA) (div_pos hLog hc))
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule hq hCs hb,
    ReceiverComparisonMargins.comparison hq zero_lt_one 0] with L hClock hVar
  intro n N te hte hSched
  let s := te/tau q L n
  have hs : 0 ≤ s := div_nonneg hte (tau_pos q L n).le
  have hsB : s < b := hClock.2.2 n (n+1) N (Nat.lt_succ_self n) te hte hSched
  have hs1 : s < 1 := hsB.trans_le (min_le_left _ _)
  have hsA : s < tol/A := hsB.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsLog : s < Real.log (1+tol)/(C+1) := hsB.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hEx : Real.exp (C*s) < 1+tol := by
    rw [←Real.exp_log (by positivity : 0 < 1+tol)]
    apply Real.exp_lt_exp.mpr
    have hh := (lt_div_iff₀ hc).mp hsLog
    linarith only [hh,hs]
  have hL := hClock.1
  have hL₀ := L_pos_of_log_eight_le hL
  let G := radialRatio L (n+1)^(2*nu q)
  let H := radialRatio L n^(nu q-3)*G
  have hDec := DeepNeutralTail.decay hq hL₀.le n
  obtain ⟨_,_,hG,hH⟩ := hDec
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hG1 : G ≤ 1 := hG.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀.le) (by positivity)))
  have hH1 : H ≤ 1 := hH.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀.le) (by positivity)))
  have hp₀ := (positionRatio_pos q L n).le
  have hp1 : (positionRatio q L n)^2 ≤ 1 := pow_le_one₀ hp₀ ((positionRatio_le_one_eighth hq hL n).trans (by norm_num))
  have hd1 : deep q L n ≤ 2 := by
    change G+(positionRatio q L n)^2*H ≤ 2
    linarith only [hG1,mul_le_one₀ hp1 (mul_nonneg (Real.rpow_nonneg (radialRatio_pos L n).le _)
      (Real.rpow_nonneg (radialRatio_pos L (n+1)).le _)) hH1]
  have hvar := hVar n
  simp only [pow_zero,one_mul] at hvar
  have hw : 0 ≤ ReferenceBox.width q L n := add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hη : (eta q L n)^2/epsilon q L n ≤ 1 := by linarith only [hvar,hw,sq_nonneg (positionRatio q L n)]
  have hr1 : timeRatio q L n ≤ 1 := (div_le_one (tau_pos q L n)).mpr (HierarchyNeutralTailClock.tau_le hq hL₀.le (Nat.le_succ n))
  have hp : accumulated q L n s ≤ 6*s := by
    dsimp only [accumulated]
    have hdS := mul_le_mul_of_nonneg_right hd1 (add_nonneg hs (sq_nonneg s))
    nlinarith only [hdS,mul_le_mul_of_nonneg_right hη hs,mul_le_mul_of_nonneg_right hr1 hs,mul_nonneg hs (sub_nonneg.mpr hs1.le)]
  have hexp := Real.exp_le_exp.mpr (mul_le_of_le_one_right hC hs1.le)
  refine ⟨hs1,Real.one_le_exp (mul_nonneg hC hs),hEx,?_⟩
  calc
    _ ≤ C*Real.exp (C*s)*(6*s) := mul_le_mul_of_nonneg_left hp (mul_nonneg hC (Real.exp_pos _).le)
    _ ≤ C*Real.exp C*(6*s) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC) (by positivity)
    _ ≤ A*s := by dsimp only [A]; nlinarith only [mul_nonneg (Real.exp_pos C).le hs]
    _ ≤ tol := by simpa only [mul_comm] using ((lt_div_iff₀ hA).mp hsA).le

end EulerLean.Scales.PresectionComparisonClock
