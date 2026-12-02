import EulerLean.Vortex.GeneralPairs

/-!
# Strict outgoing pair geometry from actual summed discrepancies

Source PDF41--42. At one query the SAME translation cancels from the
two midpoint errors. Their sum controls the literal q difference with
no factor two. Genuine reference length/separation intervals and small
actual vector/midpoint discrepancies then improve the weak pair stops.
No trajectory, reference producer, zero impulse, cone, ODE or PDE law
is assigned, and no time/phase/clock or stopping argument is introduced.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingPairGeometryImprovementC1
open Set ConfigurationField GeneralPairs

theorem bounds (y z:Configuration) (a:Plane) {κ ap ε:ℝ}
    (hκ:0<κ) (_hap:0<ap) (hapmax:ap≤1/2) (hε:0≤ε ∧ ε≤1/8)
    (hRef1:1≤‖d₁ z‖ ∧ ‖d₁ z‖≤3/2)
    (hRef2:1≤‖d₂ z‖ ∧ ‖d₂ z‖≤3/2)
    (hRefQ:κ/2≤‖q z‖ ∧ ‖q z‖≤6*κ)
    (hVector:‖d₁ y-d₁ z‖+‖d₂ y-d₂ z‖≤ε)
    (hMidpoint:‖m₁ y-a-m₁ z‖+‖m₂ y-a-m₂ z‖≤ε*κ) :
    q y-q z=(m₁ y-a-m₁ z)-(m₂ y-a-m₂ z) ∧
    ‖q y-q z‖≤ε*κ ∧
    (ap<‖d₁ y‖ ∧ ‖d₁ y‖<2) ∧ (ap<‖d₂ y‖ ∧ ‖d₂ y‖<2) ∧
    3*κ/8≤‖q y‖ ∧ ‖q y‖<7*κ ∧ κ/4<‖q y‖ :=by
  have hQ:q y-q z=(m₁ y-a-m₁ z)-(m₂ y-a-m₂ z):=by
    unfold q
    symm
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right]
  have hQN:‖q y-q z‖≤ε*κ:=by
    rw [hQ]
    exact (norm_sub_le _ _).trans hMidpoint
  have hD1:‖d₁ y-d₁ z‖≤ε:=
    (le_add_of_nonneg_right (norm_nonneg (d₂ y-d₂ z))).trans hVector
  have hD2:‖d₂ y-d₂ z‖≤ε:=
    (le_add_of_nonneg_left (norm_nonneg (d₁ y-d₁ z))).trans hVector
  have hN1:=abs_le.mp ((abs_norm_sub_norm_le (d₁ y) (d₁ z)).trans hD1)
  have hN2:=abs_le.mp ((abs_norm_sub_norm_le (d₂ y) (d₂ z)).trans hD2)
  have hPair1:ap<‖d₁ y‖ ∧ ‖d₁ y‖<2:=by
    constructor
    · linarith only [hN1.1,hRef1.1,hε.2,hapmax]
    · linarith only [hN1.2,hRef1.2,hε.2]
  have hPair2:ap<‖d₂ y‖ ∧ ‖d₂ y‖<2:=by
    constructor
    · linarith only [hN2.1,hRef2.1,hε.2,hapmax]
    · linarith only [hN2.2,hRef2.2,hε.2]
  have hScaled:ε*κ≤κ/8:=by
    calc
      _≤(1/8:ℝ)*κ:=mul_le_mul_of_nonneg_right hε.2 hκ.le
      _=κ/8:=by ring
  have hNQ:=abs_le.mp ((abs_norm_sub_norm_le (q y) (q z)).trans hQN)
  have hLower:3*κ/8≤‖q y‖:=by linarith only [hNQ.1,hRefQ.1,hScaled]
  have hUpper:‖q y‖<7*κ:=by linarith only [hNQ.2,hRefQ.2,hScaled,hκ]
  have hStrict:κ/4<‖q y‖:=by linarith only [hLower,hκ]
  exact ⟨hQ,hQN,hPair1,hPair2,hLower,hUpper,hStrict⟩

end EulerLean.Vortex.SourceOutgoingPairGeometryImprovementC1
