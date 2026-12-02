import EulerLean.Scales.HierarchyNeutralTailSums
import EulerLean.Scales.HierarchyNeutralTailClock
import EulerLean.Scales.OutgoingCompanionClockBound

/-!
# Scalar normalization of finite neutral-tail weights

Printed45 and48: explicit real-sequence upper bounds imply the two scalar
epsilon estimates on the ORIGINAL finite Ico(n+1,N+1) and clock tau_n.
No actual transported impulse, grouped cost or all-stage bound is supplied
by this numerical leaf. Empty tails and n=0 are retained.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.HierarchyNeutralTailWeights

private theorem circulation_size_eq (q L:ℝ) (j:ℕ) :
    Gamma q L j*(d q L j)^2=(Gamma q L j)^2*tau q L j := by
  rw [tau]
  field_simp [(Gamma_pos q L j).ne']

theorem cost_bound {q L CB t:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hCB:0≤CB) (ht:0≤t) (n N:ℕ) (B:ℕ→ℝ)
    (hB:∀j∈Finset.Ico (n+1) (N+1),B j≤CB*((d q L j)^2+Gamma q L j*t)) :
    (tau q L n/(R L n)^4)*(∑j∈Finset.Ico (n+1) (N+1),Gamma q L j*B j)≤
      2*CB*epsilon q L n*(1+t/tau q L n) := by
  let J:=Finset.Ico (n+1) (N+1)
  have hL0:=L_pos_of_log_eight_le hL
  have hτ:=tau_pos q L n
  have hSq:=HierarchyNeutralTailSums.circulation_sq_sum hq hL n N
  have hSize:=HierarchyNeutralTailSums.circulation_size_sq_sum hq hL n N
  have hSum:(∑j∈J,Gamma q L j*B j)≤
      CB*(2*(Gamma q L (n+1)*(d q L (n+1))^2)+2*(Gamma q L (n+1))^2*t) := by
    calc
      _ ≤ ∑j∈J,CB*(Gamma q L j*(d q L j)^2+(Gamma q L j)^2*t) := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          _ ≤ Gamma q L j*(CB*((d q L j)^2+Gamma q L j*t)) :=
            mul_le_mul_of_nonneg_left (hB j hj) (Gamma_pos q L j).le
          _ = _ := by ring
      _ = CB*((∑j∈J,Gamma q L j*(d q L j)^2)+(∑j∈J,(Gamma q L j)^2)*t) := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add hSize (mul_le_mul_of_nonneg_right hSq ht)) hCB
  have hNext:Gamma q L (n+1)*(d q L (n+1))^2≤(Gamma q L (n+1))^2*tau q L n := by
    rw [circulation_size_eq]
    exact mul_le_mul_of_nonneg_left
      (HierarchyNeutralTailClock.tau_le hq hL0.le (Nat.le_succ n)) (sq_nonneg _)
  have hSum':(∑j∈J,Gamma q L j*B j)≤2*CB*(Gamma q L (n+1))^2*(tau q L n+t) := by
    calc
      _ ≤ CB*(2*((Gamma q L (n+1))^2*tau q L n)+2*(Gamma q L (n+1))^2*t) :=
        hSum.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hNext (by norm_num:0≤(2:ℝ))) le_rfl) hCB)
      _ = _ := by ring
  calc
    _ ≤ (tau q L n/(R L n)^4)*(2*CB*(Gamma q L (n+1))^2*(tau q L n+t)) :=
      mul_le_mul_of_nonneg_left hSum' (div_nonneg hτ.le (pow_pos (R_pos L n) 4).le)
    _ = 2*CB*((tau q L n)^2*(Gamma q L (n+1))^2/(R L n)^4)*(1+t/tau q L n) := by
      field_simp [hτ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (HierarchyNeutralTailClock.epsilon_clock_le hL0 n)
        (mul_nonneg (by norm_num) hCB))
      (add_nonneg (by norm_num) (div_nonneg ht hτ.le))

theorem impulse_bound {q L CI t:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hCI:0≤CI) (ht:0≤t) (n N:ℕ) (I:ℕ→ℝ)
    (hI:∀j∈Finset.Ico (n+1) (N+1),
      I j≤CI*h L^beta q*R L (j-1)^(nu q-3)*
        (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2)) :
    (tau q L n/(R L n)^3)*(∑j∈Finset.Ico (n+1) (N+1),I j)≤
      2*CI*epsilon q L n*(t/tau q L n+(t/tau q L n)^2) := by
  let J:=Finset.Ico (n+1) (N+1)
  have hL0:=L_pos_of_log_eight_le hL
  have hτ:=tau_pos q L n
  have hh:=Real.rpow_pos_of_pos (h_pos L) (beta q)
  have hAge:0≤t/tau q L n+(t/tau q L n)^2:=add_nonneg (div_nonneg ht hτ.le) (sq_nonneg _)
  have hTime:0≤tau q L n*t+t^2:=add_nonneg (mul_nonneg hτ.le ht) (sq_nonneg _)
  have hSum:(∑j∈J,I j)≤CI*h L^beta q*(tau q L n*t+t^2)*
      (2*(R L n^(nu q-3)*(Gamma q L (n+1))^2)) := by
    calc
      _ ≤ ∑j∈J,(CI*h L^beta q*(tau q L n*t+t^2))*
          (R L (j-1)^(nu q-3)*(Gamma q L j)^2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hclock:=HierarchyNeutralTailClock.tau_le hq hL0.le
          ((Nat.le_succ n).trans (Finset.mem_Ico.mp hj).1)
        have hTerm:Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2≤
            (Gamma q L j)^2*(tau q L n*t+t^2) := by
          calc
            _ = (Gamma q L j)^2*(tau q L j*t+t^2) := by rw [circulation_size_eq];ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right hclock ht) le_rfl) (sq_nonneg _)
        calc
          _ ≤ CI*h L^beta q*R L (j-1)^(nu q-3)*
              ((Gamma q L j)^2*(tau q L n*t+t^2)) :=
            (hI j hj).trans (mul_le_mul_of_nonneg_left hTerm
              (mul_nonneg (mul_nonneg hCI hh.le) (Real.rpow_pos_of_pos (R_pos L _) _).le))
          _ = _ := by ring
      _ = (CI*h L^beta q*(tau q L n*t+t^2))*
          (∑j∈J,R L (j-1)^(nu q-3)*(Gamma q L j)^2) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (HierarchyNeutralTailSums.hessian_circulation_sq_sum hq hL n N)
        (mul_nonneg (mul_nonneg hCI hh.le) hTime)
  have hPower:R L n^(nu q-3)*R L n=R L n^(nu q-2) := by
    calc
      _ = R L n^(nu q-3)*R L n^(1:ℝ) := by rw [Real.rpow_one]
      _ = R L n^((nu q-3)+1) := (Real.rpow_add (R_pos L n) _ _).symm
      _ = _ := by congr 1;ring
  have hExtra:(tau q L n*h L^beta q)*R L n^(nu q-2)≤1 :=
    mul_le_one₀ (OutgoingCompanionClockBound.bound hq hL0.le n).2
      (Real.rpow_pos_of_pos (R_pos L n) _).le
      (ExteriorHierarchySums.radius_power_le_one hL0.le (by have := two_lt_nu hq;linarith) n)
  calc
    _ ≤ (tau q L n/(R L n)^3)*(CI*h L^beta q*(tau q L n*t+t^2)*
        (2*(R L n^(nu q-3)*(Gamma q L (n+1))^2))) :=
      mul_le_mul_of_nonneg_left hSum (div_nonneg hτ.le (pow_pos (R_pos L n) 3).le)
    _ = (2*CI*((tau q L n)^2*(Gamma q L (n+1))^2/(R L n)^4)*
        (t/tau q L n+(t/tau q L n)^2))*((tau q L n*h L^beta q)*R L n^(nu q-2)) := by
      rw [←hPower]
      field_simp [hτ.ne',(R_pos L n).ne']
    _ ≤ 2*CI*((tau q L n)^2*(Gamma q L (n+1))^2/(R L n)^4)*
        (t/tau q L n+(t/tau q L n)^2) :=
      mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCI)
          (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_pos (R_pos L n) 4).le)) hAge) hExtra
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (HierarchyNeutralTailClock.epsilon_clock_le hL0 n)
        (mul_nonneg (by norm_num) hCI)) hAge

end EulerLean.Scales.HierarchyNeutralTailWeights
