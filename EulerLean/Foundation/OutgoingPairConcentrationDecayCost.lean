import EulerLean.Foundation.OutgoingPairConcentrationCost

/-!
# The literal companion cost along an honest outgoing separation curve

Source PDF31--32,41--42. A continuous separation D on the CLOSED stage
and the true lower bound D(s)>=c*(K+s) first give positive denominators,
reciprocal-power continuity and genuine interval integrability of the
ENTIRE existing companionCost. Only afterward are inverse powers compared
and integrated. ONE conservative c^-6 covers all four powers 2,3,4,6.

The original-clock coefficients of SourceOutgoingCompanionClock are
unchanged. No actual field cap, material identity, raw essential norm,
PDE concentration, time reset or duration-dependent forcing is assumed
or produced. The remote-plus-companion Hessian square remains separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingPairConcentrationDecayCost
open Set Filter MeasureTheory OutgoingPairConcentrationCost
open scoped Topology

theorem bound {K S c ap m:ℝ} (hK:1≤K) (hS:0≤S) (hc:0<c) (hc1:c≤1)
    (hap:0<ap) (hm:0≤m) (D:ℝ→ℝ) (hD:ContinuousOn D (Icc (0:ℝ) S))
    (hLower:∀s∈Icc (0:ℝ) S,c*(K+s)≤D s) :
    IntervalIntegrable (fun s:ℝ=>companionCost ap m (D s)) volume 0 S ∧
    (∫s in 0..S,companionCost ap m (D s))≤(67360+6144/ap+16384*m)/(c^6*K):=by
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hBase (s:ℝ) (hs:s∈Icc (0:ℝ) S):0<K+s:=
    hK0.trans_le (le_add_of_nonneg_right hs.1)
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) S):0<D s:=
    (mul_pos hc (hBase s hs)).trans_le (hLower s hs)
  have hI (p:ℕ):IntervalIntegrable (fun s:ℝ=>((D s)^p)⁻¹) volume 0 S:=
    ((hD.pow p).inv₀ (fun s hs=>pow_ne_zero p (hPos s hs).ne')).intervalIntegrable_of_Icc hS
  have hCost:IntervalIntegrable (fun s:ℝ=>companionCost ap m (D s)) volume 0 S:=
    ((((hI 2).const_mul 32).add ((((hI 3).const_mul (6144/ap)).add
      ((hI 2).const_mul (16384*m))).add ((hI 4).const_mul 1536))).add
      ((hI 3).const_mul 256)).add ((hI 6).const_mul 65536)
  have hRef:=OutgoingPairConcentrationCost.bound hK hS hap hm
  have hBound (s:ℝ) (hs:s∈Icc (0:ℝ) S):
      companionCost ap m (D s)≤(c^6)⁻¹*companionCost ap m (K+s):=by
    have hInv (p:ℕ) (hp:p≤6):((D s)^p)⁻¹≤(c^6)⁻¹*((K+s)^p)⁻¹:=by
      have hPow: (c*(K+s))^p≤(D s)^p:=
        pow_le_pow_left₀ (mul_nonneg hc.le (hBase s hs).le) (hLower s hs) p
      have hC:(c^p)⁻¹≤(c^6)⁻¹:=
        inv_anti₀ (pow_pos hc 6) (pow_le_pow_of_le_one hc.le hc1 hp)
      calc
        _≤((c*(K+s))^p)⁻¹:=inv_anti₀ (pow_pos (mul_pos hc (hBase s hs)) p) hPow
        _=(c^p)⁻¹*((K+s)^p)⁻¹:=by rw [mul_pow,mul_inv_rev,mul_comm]
        _≤(c^6)⁻¹*((K+s)^p)⁻¹:=mul_le_mul_of_nonneg_right hC
          (inv_nonneg.mpr (pow_nonneg (hBase s hs).le p))
    dsimp only [companionCost]
    calc
      _≤32*((c^6)⁻¹*((K+s)^2)⁻¹)+
          (6144/ap*((c^6)⁻¹*((K+s)^3)⁻¹)+16384*m*((c^6)⁻¹*((K+s)^2)⁻¹)+
            1536*((c^6)⁻¹*((K+s)^4)⁻¹))+
          256*((c^6)⁻¹*((K+s)^3)⁻¹)+65536*((c^6)⁻¹*((K+s)^6)⁻¹):=by
        exact add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hInv 2 (by norm_num)) (by norm_num))
          (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hInv 3 (by norm_num)) (div_nonneg (by norm_num) hap.le))
            (mul_le_mul_of_nonneg_left (hInv 2 (by norm_num)) (mul_nonneg (by norm_num) hm)))
            (mul_le_mul_of_nonneg_left (hInv 4 (by norm_num)) (by norm_num))))
          (mul_le_mul_of_nonneg_left (hInv 3 (by norm_num)) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hInv 6 (by norm_num)) (by norm_num))
      _=_:=by ring
  have hFactor:0≤(c^6)⁻¹:=inv_nonneg.mpr (pow_nonneg hc.le 6)
  have hComp:=intervalIntegral.integral_mono_on hS hCost (hRef.1.const_mul ((c^6)⁻¹)) hBound
  refine ⟨hCost,?_⟩
  calc
    _≤(c^6)⁻¹*(∫s in 0..S,companionCost ap m (K+s)):=by
      simpa only [intervalIntegral.integral_const_mul] using hComp
    _≤(c^6)⁻¹*((67360+6144/ap+16384*m)/K):=mul_le_mul_of_nonneg_left hRef.2 hFactor
    _=_:=by simp only [div_eq_mul_inv,mul_inv_rev];ring

end EulerLean.OutgoingPairConcentrationDecayCost
