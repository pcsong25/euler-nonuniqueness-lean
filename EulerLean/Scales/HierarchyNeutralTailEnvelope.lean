import EulerLean.Scales.HierarchyNeutralTailWeights

/-! Printed45,48: the two genuine numerical upper-tail weights pay the
same quartic physical-age envelope. This is scalar sequence arithmetic;
an actual Euler consumer must derive every impulse and grouped-cost bound
on its original OWN finite tail before applying this lemma. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.HierarchyNeutralTailEnvelope

private theorem polynomial_bounds {T:ℝ} (hT:0≤T):
    1+T≤(1+T)^4 ∧ T+T^2≤(1+T)^4:=by
  have hBase:(1:ℝ)≤1+T:=le_add_of_nonneg_right hT
  have hBase0:0≤1+T:=(by norm_num:(0:ℝ)≤1).trans hBase
  have hLinear:1+T≤(1+T)^2:=by
    calc
      _=(1+T)*1:=(mul_one _).symm
      _≤(1+T)*(1+T):=mul_le_mul_of_nonneg_left hBase hBase0
      _=(1+T)^2:=(pow_two _).symm
  have hOne:(1:ℝ)≤(1+T)^2:=hBase.trans hLinear
  have hSquare:(1+T)^2≤(1+T)^4:=by
    calc
      _=(1+T)^2*1:=(mul_one _).symm
      _≤(1+T)^2*(1+T)^2:=mul_le_mul_of_nonneg_left hOne (sq_nonneg (1+T))
      _=(1+T)^4:=(pow_add (1+T) 2 2).symm
  have hQuadratic:T+T^2≤(1+T)^2:=by
    calc
      _≤T+T^2+(1+T):=le_add_of_nonneg_right hBase0
      _=(1+T)^2:=by ring
  exact ⟨hLinear.trans hSquare,hQuadratic.trans hSquare⟩

/-- BOTH upper derivative weights, on the original tail and clock, have
one explicit quartic envelope. No actual moment bound is supplied here. -/
theorem upper_bound {q L CI CB t:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hCI:0≤CI) (hCB:0≤CB) (ht:0≤t) (n N:ℕ) (I B:ℕ→ℝ)
    (hI:∀j∈Finset.Ico (n+1) (N+1),
      I j≤CI*h L^beta q*R L (j-1)^(nu q-3)*
        (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2))
    (hB:∀j∈Finset.Ico (n+1) (N+1),B j≤CB*((d q L j)^2+Gamma q L j*t)):
    let J:=Finset.Ico (n+1) (N+1)
    let X:=(tau q L n/(R L n)^3)*(∑j∈J,I j)
    let Y:=(tau q L n/(R L n)^4)*(∑j∈J,Gamma q L j*B j)
    let F:=(192*CI+1536*CB)*epsilon q L n*(1+t/tau q L n)^4
    16*X+96*Y≤F ∧ 96*X+768*Y≤F:=by
  dsimp only
  let X:=(tau q L n/(R L n)^3)*(∑j∈Finset.Ico (n+1) (N+1),I j)
  let Y:=(tau q L n/(R L n)^4)*(∑j∈Finset.Ico (n+1) (N+1),Gamma q L j*B j)
  let T:=t/tau q L n
  let P:=(1+T)^4
  have hPoly:=polynomial_bounds (div_nonneg ht (tau_pos q L n).le)
  have hE:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hP:0≤P:=by dsimp only [P];positivity
  have hX:X≤2*CI*epsilon q L n*P:=
    (HierarchyNeutralTailWeights.impulse_bound hq hL hCI ht n N I hI).trans
      (mul_le_mul_of_nonneg_left hPoly.2 (by positivity))
  have hY:Y≤2*CB*epsilon q L n*P:=
    (HierarchyNeutralTailWeights.cost_bound hq hL hCB ht n N B hB).trans
      (mul_le_mul_of_nonneg_left hPoly.1 (by positivity))
  have hFirst:16*X+96*Y≤(32*CI+192*CB)*epsilon q L n*P:=by
    calc
      _≤16*(2*CI*epsilon q L n*P)+96*(2*CB*epsilon q L n*P):=
        add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
          (mul_le_mul_of_nonneg_left hY (by norm_num))
      _=_:=by ring
  have hSecond:96*X+768*Y≤(192*CI+1536*CB)*epsilon q L n*P:=by
    calc
      _≤96*(2*CI*epsilon q L n*P)+768*(2*CB*epsilon q L n*P):=
        add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
          (mul_le_mul_of_nonneg_left hY (by norm_num))
      _=_:=by ring
  exact ⟨hFirst.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hCI,hCB]) hE) hP),hSecond⟩

end EulerLean.Scales.HierarchyNeutralTailEnvelope
