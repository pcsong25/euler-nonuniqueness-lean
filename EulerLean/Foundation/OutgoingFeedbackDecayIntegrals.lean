import EulerLean.Foundation.OutgoingTriangularFeedback
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The finite decay integrals in the outgoing coupled comparison

Source PDF42. Genuine reciprocal primitives and FTC prove the inverse
cube integral. Pointwise nonnegative majorants then give BOTH feedback
integrals with the same K^-2 bound; the finite endpoint is never hidden.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingFeedbackDecayIntegrals
open Set Filter MeasureTheory
open scoped Topology

theorem inverse_cube {K T:ℝ} (hK:0<K) (hT:0≤T) :
    IntervalIntegrable (fun s:ℝ=>((K+s)^3)⁻¹) volume 0 T ∧
    (∫s in 0..T,((K+s)^3)⁻¹)=1/(2*K^2)-1/(2*(K+T)^2) ∧
    (∫s in 0..T,((K+s)^3)⁻¹)≤1/(2*K^2) :=by
  let F:ℝ→ℝ:=fun s=>-((1/2:ℝ)/(K+s)^2)
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) T):0<K+s:=by linarith only [hK,hs.1]
  have hI:IntervalIntegrable (fun s:ℝ=>((K+s)^3)⁻¹) volume 0 T:=
    (((continuousOn_const.add continuousOn_id).pow 3).inv₀
      (fun s hs=>pow_ne_zero 3 (hPos s hs).ne')).intervalIntegrable_of_Icc hT
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) T):HasDerivAt F (((K+s)^3)⁻¹) s:=by
    have hh:=(((((hasDerivAt_id s).const_add K).pow 2).inv
      (pow_ne_zero 2 (hPos s hs).ne')).const_mul (1/2:ℝ)).neg
    convert! hh using 1
    dsimp only [Pi.pow_apply,id_eq]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_one]
    field_simp [(hPos s hs).ne']
  have hEq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun s hs=>(hD s hs).continuousAt.continuousWithinAt)
    (fun s hs=>hD s (Ioo_subset_Icc_self hs)) hI
  have hEval:F T-F 0=1/(2*K^2)-1/(2*(K+T)^2):=by
    dsimp only [F]
    simp only [add_zero,div_div]
    ring
  rw [hEval] at hEq
  exact ⟨hI,hEq,by rw [hEq];exact sub_le_self _ (by positivity)⟩

theorem feedback {K T:ℝ} (hK:1≤K) (hT:0≤T) :
    IntervalIntegrable (fun s:ℝ=>((K+s)^4)⁻¹*(1+s)) volume 0 T ∧
    IntervalIntegrable (fun s:ℝ=>((K+s)^4)⁻¹*(s+s^2)) volume 0 T ∧
    (∫s in 0..T,((K+s)^4)⁻¹*(1+s))≤1/(2*K^2) ∧
    (∫s in 0..T,((K+s)^4)⁻¹*(s+s^2))≤T/(2*K^2) :=by
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) T):0<K+s:=by linarith only [hK0,hs.1]
  have hW:ContinuousOn (fun s:ℝ=>((K+s)^4)⁻¹) (Icc (0:ℝ) T):=
    ((continuousOn_const.add continuousOn_id).pow 4).inv₀
      (fun s hs=>pow_ne_zero 4 (hPos s hs).ne')
  have hI1:IntervalIntegrable (fun s:ℝ=>((K+s)^4)⁻¹*(1+s)) volume 0 T:=
    (hW.mul (continuousOn_const.add continuousOn_id)).intervalIntegrable_of_Icc hT
  have hI2:IntervalIntegrable (fun s:ℝ=>((K+s)^4)⁻¹*(s+s^2)) volume 0 T:=
    (hW.mul (continuousOn_id.add (continuousOn_id.pow 2))).intervalIntegrable_of_Icc hT
  have hC:=inverse_cube hK0 hT
  have hBound (s:ℝ) (hs:s∈Icc (0:ℝ) T):((K+s)^4)⁻¹*(1+s)≤((K+s)^3)⁻¹:=by
    calc
      _≤((K+s)^4)⁻¹*(K+s):=mul_le_mul_of_nonneg_left (by linarith only [hK]) (by positivity)
      _= ((K+s)^3)⁻¹:=by field_simp [(hPos s hs).ne']
  have hFirst:(∫s in 0..T,((K+s)^4)⁻¹*(1+s))≤1/(2*K^2):=
    (intervalIntegral.integral_mono_on hT hI1 hC.1 hBound).trans hC.2.2
  have hLast (s:ℝ) (hs:s∈Icc (0:ℝ) T):
      ((K+s)^4)⁻¹*(s+s^2)≤T*(((K+s)^4)⁻¹*(1+s)):=by
    calc
      _=s*(((K+s)^4)⁻¹*(1+s)):=by ring
      _≤T*(((K+s)^4)⁻¹*(1+s)):=mul_le_mul_of_nonneg_right hs.2
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (hPos s hs).le 4)) (by linarith only [hs.1]))
  have hSecond:=(intervalIntegral.integral_mono_on hT hI2 (hI1.const_mul T) hLast).trans
    (by simpa only [intervalIntegral.integral_const_mul] using mul_le_mul_of_nonneg_left hFirst hT)
  refine ⟨hI1,hI2,hFirst,hSecond.trans_eq ?_⟩
  ring

end EulerLean.OutgoingFeedbackDecayIntegrals
