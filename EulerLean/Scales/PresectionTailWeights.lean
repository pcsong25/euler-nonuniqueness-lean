import EulerLean.Scales.DeepNeutralTail

/-! Printed pp. 44–45, 55. Before the adjacent outgoing section only
deeper donors can have a second moment growing with their age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.PresectionTailWeights

/-- Separate the compact adjacent cluster before summation. The deep
quadrupole and dipole have different Gaussian factors. All ages use
physical time from zero. The deep index set can be empty. -/
theorem bounds {q L CI CB t : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hCI : 0 ≤ CI) (hCB : 0 ≤ CB) (ht : 0 ≤ t) {n N : ℕ} (hn : n+1 ≤ N) (I B : ℕ → ℝ)
    (hIa : I (n+1) ≤ CI*h L^beta q*R L n^(nu q-3)*(Gamma q L (n+1)*(d q L (n+1))^2*t))
    (hBa : B (n+1) ≤ CB*(d q L (n+1))^2)
    (hi : ∀ j ∈ Finset.Ico (n+2) (N+1), I j ≤ CI*h L^beta q*R L (j-1)^(nu q-3)*
      (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2))
    (hb : ∀ j ∈ Finset.Ico (n+2) (N+1), B j ≤ CB*((d q L j)^2+Gamma q L j*t)) :
    let J := Finset.Ico (n+1) (N+1)
    let s := t/tau q L n
    let r := timeRatio q L n
    let r' := tau q L (n+2)/tau q L n
    let G := radialRatio L (n+1)^(2*nu q)
    let H := radialRatio L n^(nu q-3)*G
    (tau q L n/(R L n)^3)*(∑ j ∈ J, I j) ≤
      CI*epsilon q L n*(positionRatio q L n)^2*(r*s+2*H*(r'*s+s^2)) ∧
    (tau q L n/(R L n)^4)*(∑ j ∈ J, Gamma q L j*B j) ≤
      CB*epsilon q L n*(r+2*G*(r'+s)) := by
  dsimp only
  let τ := tau q L n
  let Rn := R L n
  let Γ := Gamma q L (n+1)
  let A := τ^2*Γ^2/Rn^4
  have hτ : 0 < τ := tau_pos q L n
  have hRn : 0 < Rn := R_pos L n
  have hΓ : 0 < Γ := Gamma_pos q L (n+1)
  have hA : A ≤ epsilon q L n := HierarchyNeutralTailClock.epsilon_clock_le (L_pos_of_log_eight_le hL) n
  have hr : 0 ≤ timeRatio q L n := div_nonneg (tau_pos q L (n+1)).le hτ.le
  have hs : 0 ≤ t/τ := div_nonneg ht hτ.le
  have hp : τ*Rn*(h L^beta q*Rn^(nu q-3))=(positionRatio q L n)^2 := by
    have hEq : Gamma q L n/Rn^3=h L^beta q*Rn^(nu q-3) := by
      simpa only [Nat.cast_ofNat] using ExteriorHierarchySums.Gamma_div_radius_pow q L n 3
    rw [←hEq]
    dsimp only [τ,Rn,tau,positionRatio]
    field_simp [(Gamma_pos q L n).ne',(R_pos L n).ne']
  have hd : Gamma q L (n+1)*(d q L (n+1))^2=Γ^2*tau q L (n+1) := by
    dsimp only [Γ,tau]
    field_simp [hΓ.ne']
  have hIa' : (τ/Rn^3)*I (n+1) ≤ CI*epsilon q L n*(positionRatio q L n)^2*(timeRatio q L n*(t/τ)) := by
    calc
      _ ≤ (τ/Rn^3)*(CI*h L^beta q*Rn^(nu q-3)*(Gamma q L (n+1)*(d q L (n+1))^2*t)) :=
        mul_le_mul_of_nonneg_left hIa (by positivity)
      _ = CI*A*(positionRatio q L n)^2*(timeRatio q L n*(t/τ)) := by
        rw [←hp,hd]; dsimp only [A,timeRatio,τ]; field_simp [hτ.ne',hRn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hCI)
        (sq_nonneg _)) (mul_nonneg hr hs)
  have hBa' : (τ/Rn^4)*(Γ*B (n+1)) ≤ CB*epsilon q L n*timeRatio q L n := by
    calc
      _ ≤ (τ/Rn^4)*(Γ*(CB*(d q L (n+1))^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBa hΓ.le) (by positivity)
      _ = CB*A*timeRatio q L n := by
        rw [mul_left_comm Γ CB,show Γ*(d q L (n+1))^2=Γ^2*tau q L (n+1) from hd]
        dsimp only [A,timeRatio,τ]; field_simp [hτ.ne',hRn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hCB) hr
  obtain ⟨hdeepI,hdeepB⟩ := DeepNeutralTail.weights hq hL hCI hCB ht ht n (n+1) N I B hi hb
  obtain ⟨hG,hH⟩ := DeepNeutralTail.successor_ratios q L n
  rw [hH] at hdeepI
  rw [hG] at hdeepB
  constructor
  · rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hn),mul_add]
    exact (add_le_add hIa' hdeepI).trans_eq (by dsimp only [τ]; ring)
  · rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hn),mul_add]
    exact (add_le_add hBa' hdeepB).trans_eq (by ring)

end EulerLean.Scales.PresectionTailWeights
