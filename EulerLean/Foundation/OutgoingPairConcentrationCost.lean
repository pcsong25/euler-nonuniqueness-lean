import EulerLean.Foundation.OutgoingFeedbackDecayIntegrals

/-!
# Finite companion concentration-cost integrals on an arbitrary outgoing stage

Source PDF31--32,41--42. The literal normalized companion spatial,
material and squared-Hessian envelopes decay as D^-2,D^-3,D^-4,D^-6.
Genuine reciprocal primitives and FTC give the inverse-square integral.
All cost integrabilities precede integral monotonicity; a nonnegative
fixed coefficient gives a bound independent of the stage duration.

This is scalar calculus for the literal companion envelope, not an
actual PDE cost or whole-union essential norm. Actual geometric gaps,
field/material identities and raw finite norms must be derived first.
Combining the companion and remote squared-Hessian terms additionally
requires the true square-of-sum inequality. Original density age and
physical-to-normalized clock conversion remain separate applications.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingPairConcentrationCost
open Set Filter MeasureTheory
open scoped Topology

def companionCost (ap m D:ℝ):ℝ :=
  32*(D^2)⁻¹+(6144/ap*(D^3)⁻¹+16384*m*(D^2)⁻¹+1536*(D^4)⁻¹)+
    256*(D^3)⁻¹+65536*(D^6)⁻¹

theorem inverse_square {K T:ℝ} (hK:0<K) (hT:0≤T) :
    IntervalIntegrable (fun s:ℝ=>((K+s)^2)⁻¹) volume 0 T ∧
    (∫s in 0..T,((K+s)^2)⁻¹)=K⁻¹-(K+T)⁻¹ ∧
    (∫s in 0..T,((K+s)^2)⁻¹)≤K⁻¹ := by
  let F:ℝ→ℝ:=fun s=>-(K+s)⁻¹
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) T):0<K+s:=by linarith only [hK,hs.1]
  have hI:IntervalIntegrable (fun s:ℝ=>((K+s)^2)⁻¹) volume 0 T:=
    (((continuousOn_const.add continuousOn_id).pow 2).inv₀
      (fun s hs=>pow_ne_zero 2 (hPos s hs).ne')).intervalIntegrable_of_Icc hT
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) T):HasDerivAt F (((K+s)^2)⁻¹) s:=by
    have hh:=(((hasDerivAt_id s).const_add K).inv (hPos s hs).ne').neg
    convert! hh using 1
    dsimp only [id_eq]
    field_simp [(hPos s hs).ne']
  have hEq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun s hs=>(hD s hs).continuousAt.continuousWithinAt)
    (fun s hs=>hD s (Ioo_subset_Icc_self hs)) hI
  have hEval:F T-F 0=K⁻¹-(K+T)⁻¹:=by dsimp only [F];simp only [add_zero];ring
  rw [hEval] at hEq
  exact ⟨hI,hEq,by rw [hEq];exact sub_le_self _ (inv_nonneg.mpr (by linarith only [hK,hT]))⟩

theorem bound {K T ap m:ℝ} (hK:1≤K) (hT:0≤T) (hap:0<ap) (hm:0≤m) :
    IntervalIntegrable (fun s:ℝ=>companionCost ap m (K+s)) volume 0 T ∧
    (∫s in 0..T,companionCost ap m (K+s))≤(67360+6144/ap+16384*m)/K := by
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) T):0<K+s:=by linarith only [hK0,hs.1]
  have hI (n:ℕ):IntervalIntegrable (fun s:ℝ=>((K+s)^n)⁻¹) volume 0 T:=
    (((continuousOn_const.add continuousOn_id).pow n).inv₀
      (fun s hs=>pow_ne_zero n (hPos s hs).ne')).intervalIntegrable_of_Icc hT
  have hCost:IntervalIntegrable (fun s:ℝ=>companionCost ap m (K+s)) volume 0 T:=
    ((((hI 2).const_mul 32).add ((((hI 3).const_mul (6144/ap)).add
      ((hI 2).const_mul (16384*m))).add ((hI 4).const_mul 1536))).add
      ((hI 3).const_mul 256)).add ((hI 6).const_mul 65536)
  have hBound (s:ℝ) (hs:s∈Icc (0:ℝ) T):companionCost ap m (K+s)≤
      (67360+6144/ap+16384*m)*((K+s)^2)⁻¹:=by
    have hOne:1≤K+s:=by linarith only [hK,hs.1]
    have hInv (n:ℕ) (hn:2≤n):((K+s)^n)⁻¹≤((K+s)^2)⁻¹:=
      inv_anti₀ (pow_pos (hPos s hs) 2) (pow_le_pow_right₀ hOne hn)
    dsimp only [companionCost]
    calc
      _≤32*((K+s)^2)⁻¹+(6144/ap*((K+s)^2)⁻¹+16384*m*((K+s)^2)⁻¹+1536*((K+s)^2)⁻¹)+
          256*((K+s)^2)⁻¹+65536*((K+s)^2)⁻¹:=by
        exact add_le_add (add_le_add (add_le_add le_rfl (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hInv 3 (by norm_num)) (div_nonneg (by norm_num) hap.le)) le_rfl)
          (mul_le_mul_of_nonneg_left (hInv 4 (by norm_num)) (by norm_num))))
          (mul_le_mul_of_nonneg_left (hInv 3 (by norm_num)) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hInv 6 (by norm_num)) (by norm_num))
      _=_:=by ring
  have hC:0≤67360+6144/ap+16384*m:=by positivity
  have hComp:=(intervalIntegral.integral_mono_on hT hCost
    ((hI 2).const_mul (67360+6144/ap+16384*m)) hBound).trans
      (by simpa only [intervalIntegral.integral_const_mul] using
        mul_le_mul_of_nonneg_left (inverse_square hK0 hT).2.2 hC)
  exact ⟨hCost,by simpa only [div_eq_mul_inv] using hComp⟩
end EulerLean.OutgoingPairConcentrationCost
