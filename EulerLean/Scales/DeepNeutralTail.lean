import EulerLean.Scales.HierarchyNeutralTailWeights

/-! Pages 43–45. Retain the first index of a finite tail in receiver units,
including the extra Hessian factor in the full-age impulse estimate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.DeepNeutralTail
open ExteriorHierarchySums

/-- Ratios of the leading squared circulation and of the mixed Hessian
weight when the adjacent donor is removed. -/
theorem successor_ratios (q L : ℝ) (n : ℕ) :
    let G := (Gamma q L (n+2)/Gamma q L (n+1))^2
    let H := R L (n+1)^(nu q-3)/R L n^(nu q-3)*G
    G = radialRatio L (n+1)^(2*nu q) ∧
    H = radialRatio L n^(nu q-3) * radialRatio L (n+1)^(2*nu q) := by
  dsimp only
  have hG : (Gamma q L (n+2)/Gamma q L (n+1))^2 = radialRatio L (n+1)^(2*nu q) := by
    rw [Gamma_eq_exp,Gamma_eq_exp,← Real.exp_sub,radialRatio_eq_exp,← Real.exp_mul,pow_two,← Real.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨hG,?_⟩
  rw [hG,show radialRatio L n = R L (n+1)/R L n from rfl,Real.div_rpow (R_pos L (n+1)).le (R_pos L n).le]

/-- The mixed factor decays uniformly even when its first exponent is
negative. The exact exponential in the second identity is printed on p. 58. -/
theorem decay {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    let G := radialRatio L (n+1)^(2*nu q)
    let H := radialRatio L n^(nu q-3)*G
    G = Real.exp (-L*(4*nu q*(n:ℝ)+6*nu q)) ∧
    H = Real.exp (-L*((6*nu q-6)*(n:ℝ)+7*nu q-3)) ∧
    G ≤ Real.exp (-L*(8*(n:ℝ)+12)) ∧ H ≤ Real.exp (-L*(6*(n:ℝ)+11)) := by
  dsimp only
  have hG : radialRatio L (n+1)^(2*nu q) = Real.exp (-L*(4*nu q*(n:ℝ)+6*nu q)) := by
    rw [radialRatio_eq_exp,←Real.exp_mul]
    congr 1
    push_cast
    ring
  have hH : radialRatio L n^(nu q-3)*radialRatio L (n+1)^(2*nu q) =
      Real.exp (-L*((6*nu q-6)*(n:ℝ)+7*nu q-3)) := by
    rw [hG,radialRatio_eq_exp,←Real.exp_mul,←Real.exp_add]
    congr 1
    ring
  have hν := (two_lt_nu hq).le
  have hprod := mul_nonneg (sub_nonneg.mpr hν) (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨hG,hH,?_,?_⟩
  · rw [hG,Real.exp_le_exp]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hL)
    nlinarith only [hν,hprod]
  · rw [hH,Real.exp_le_exp]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hL)
    nlinarith only [hν,hprod]

/-- k is the last excluded index. The receiver has index n and clock τ_n.
The input u is the time used in the pair-size bound; u=0 for a quiet
configuration. The impulse always uses physical time t from zero. -/
theorem weights {q L CI CB t u : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hCI : 0 ≤ CI) (hCB : 0 ≤ CB) (ht : 0 ≤ t) (hu : 0 ≤ u) (n k N : ℕ)
    (I B : ℕ → ℝ)
    (hi : ∀ j ∈ Finset.Ico (k+1) (N+1), I j ≤ CI*h L^beta q*R L (j-1)^(nu q-3)*
      (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2))
    (hb : ∀ j ∈ Finset.Ico (k+1) (N+1), B j ≤ CB*((d q L j)^2+Gamma q L j*u)) :
    let J := Finset.Ico (k+1) (N+1)
    let τ := tau q L n
    let r := tau q L (k+1)/τ
    let s := t/τ
    let G := (Gamma q L (k+1)/Gamma q L (n+1))^2
    let H := R L k^(nu q-3)/R L n^(nu q-3)*G
    (τ/(R L n)^3)*(∑ j ∈ J, I j) ≤ 2*CI*epsilon q L n*(positionRatio q L n)^2*H*(r*s+s^2) ∧
    (τ/(R L n)^4)*(∑ j ∈ J, Gamma q L j*B j) ≤ 2*CB*epsilon q L n*G*(r+u/τ) := by
  dsimp only
  let J := Finset.Ico (k+1) (N+1)
  let τ := tau q L n
  let τf := tau q L (k+1)
  let Rn := R L n
  let hn := R L n^(nu q-3)
  let hk := R L k^(nu q-3)
  let gn := Gamma q L (n+1)
  let gk := Gamma q L (k+1)
  let F := h L^beta q
  let A := τ^2*gn^2/Rn^4
  let G := (gk/gn)^2
  let H := hk/hn*G
  have hτ : 0 < τ := tau_pos q L n
  have hτf : 0 < τf := tau_pos q L (k+1)
  have hRn : 0 < Rn := R_pos L n
  have hgn : 0 < gn := Gamma_pos q L (n+1)
  have hhn : 0 < hn := Real.rpow_pos_of_pos (R_pos L n) _
  have hhk : 0 < hk := Real.rpow_pos_of_pos (R_pos L k) _
  have hF : 0 < F := Real.rpow_pos_of_pos (h_pos L) _
  have hH : 0 ≤ H := mul_nonneg (div_nonneg hhk.le hhn.le) (sq_nonneg _)
  have hAge : 0 ≤ (τf/τ)*(t/τ)+(t/τ)^2 := by positivity
  have hClock (j : ℕ) (hj : j ∈ J) : tau q L j ≤ τf :=
    HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hL).le (Finset.mem_Ico.mp hj).1
  have hd2 (j : ℕ) : Gamma q L j*(d q L j)^2 = (Gamma q L j)^2*tau q L j := by
    rw [tau]
    field_simp [(Gamma_pos q L j).ne']
  have hI : (∑ j ∈ J, I j) ≤ (CI*F*(τf*t+t^2))*(2*(hk*gk^2)) := by
    calc
      _ ≤ ∑ j ∈ J,(CI*F*(τf*t+t^2))*(R L (j-1)^(nu q-3)*(Gamma q L j)^2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hterm : Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2 ≤ (Gamma q L j)^2*(τf*t+t^2) := by
          rw [hd2,mul_add,mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hClock j hj) ht) (sq_nonneg _)) le_rfl
        exact (hi j hj).trans ((mul_le_mul_of_nonneg_left hterm
          (mul_nonneg (mul_nonneg hCI hF.le) (Real.rpow_pos_of_pos (R_pos L _) _).le)).trans_eq (by ring))
      _ = (CI*F*(τf*t+t^2))*(∑ j ∈ J,R L (j-1)^(nu q-3)*(Gamma q L j)^2) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (HierarchyNeutralTailSums.hessian_circulation_sq_sum hq hL k N)
        (mul_nonneg (mul_nonneg hCI hF.le) (add_nonneg (mul_nonneg hτf.le ht) (sq_nonneg t)))
  have hB : (∑ j ∈ J, Gamma q L j*B j) ≤ (CB*(τf+u))*(2*gk^2) := by
    calc
      _ ≤ ∑ j ∈ J,(CB*(τf+u))*(Gamma q L j)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          _ ≤ Gamma q L j*(CB*((d q L j)^2+Gamma q L j*u)) :=
            mul_le_mul_of_nonneg_left (hb j hj) (Gamma_pos q L j).le
          _ = CB*((Gamma q L j)^2*(tau q L j+u)) := by
            rw [←mul_assoc, mul_comm (Gamma q L j) CB,mul_assoc,mul_add,hd2]
            ring
          _ ≤ CB*((Gamma q L j)^2*(τf+u)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add (hClock j hj) le_rfl) (sq_nonneg _)) hCB
          _ = _ := by ring
      _ = (CB*(τf+u))*(∑ j ∈ J,(Gamma q L j)^2) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (HierarchyNeutralTailSums.circulation_sq_sum hq hL k N)
        (mul_nonneg hCB (add_nonneg hτf.le hu))
  have hp : τ*Rn*(F*hn) = (positionRatio q L n)^2 := by
    change tau q L n*R L n*(h L^beta q*R L n^(nu q-3)) = _
    have hEq : Gamma q L n/(R L n)^3 = h L^beta q*R L n^(nu q-3) := by
      simpa only [Nat.cast_ofNat] using Gamma_div_radius_pow q L n 3
    rw [← hEq,tau,positionRatio]
    field_simp [(Gamma_pos q L n).ne',(R_pos L n).ne']
  have hA : A ≤ epsilon q L n := HierarchyNeutralTailClock.epsilon_clock_le (L_pos_of_log_eight_le hL) n
  constructor
  · calc
      _ ≤ (τ/Rn^3)*((CI*F*(τf*t+t^2))*(2*(hk*gk^2))) :=
        mul_le_mul_of_nonneg_left hI (div_nonneg hτ.le (pow_pos hRn _).le)
      _ = 2*CI*A*(positionRatio q L n)^2*H*((τf/τ)*(t/τ)+(t/τ)^2) := by
        rw [← hp]
        dsimp only [H,G,A]
        field_simp [hRn.ne',hτ.ne',hgn.ne',hhn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) (sq_nonneg _)) hH) hAge
  · calc
      _ ≤ (τ/Rn^4)*((CB*(τf+u))*(2*gk^2)) :=
        mul_le_mul_of_nonneg_left hB (div_nonneg hτ.le (pow_pos hRn _).le)
      _ = 2*CB*A*G*(τf/τ+u/τ) := by
        dsimp only [G,A]
        field_simp [hRn.ne',hτ.ne',hgn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) (sq_nonneg _)) (by positivity)

end EulerLean.Scales.DeepNeutralTail
