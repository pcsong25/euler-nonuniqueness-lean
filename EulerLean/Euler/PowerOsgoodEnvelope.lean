import EulerLean.Euler.RelativeWorkBound
import EulerLean.Euler.OsgoodModulus
import EulerLean.Euler.NonlinearOsgoodUniqueness

/-!
# Actual power-family optimization and scalar energy Osgood uniqueness

Source PDF87. A genuine bound for EVERY finite real q>=3 is optimized
by q=max(3,log(B/r)), after B,C and the physical energy value r are fixed.
The true product r^(1-1/q)*B^(1/q)=r*exp(log(B/r)/q) and positivity give
3*exp(1)*C times the already proved Osgood modulus. The r=0 case uses an
actual positive power, never an undefined logarithmic limit.

The final analytic lemma applies the existing genuine Banach FTC/Osgood
theorem to a nonnegative scalar C1-extension energy with its true
integrable derivative, proving zero from zero initial energy. These are
explicit generic calculus hypotheses; no actual Euler energy law,
work estimate, CZ bound, initial datum or uniqueness of patches is
postulated. The actual PDE/flow application must derive every input.
-/
noncomputable section
namespace EulerLean.Euler.PowerOsgoodEnvelope
open Set Filter
open scoped Topology

lemma power_product {B r q:ℝ} (hB:0<B) (hr:0<r):
    r^(1-1/q)*B^(1/q)=r*Real.exp (Real.log (B/r)/q):=by
  rw [Real.rpow_def_of_pos hr,Real.rpow_def_of_pos hB,←Real.exp_add]
  calc
    _ = Real.exp (Real.log r+Real.log (B/r)/q):=by
      congr 1
      rw [Real.log_div hB.ne' hr.ne']
      ring
    _ = _:=by rw [Real.exp_add,Real.exp_log hr]

theorem le_osgood {B C r v:ℝ} (hB:0<B) (hC:0≤C) (hr:0≤r) (hrB:r≤B)
    (hv:∀q:ℝ,3≤q→v≤C*q*r^(1-1/q)*B^(1/q)):
    v≤(3*Real.exp 1*C)*Osgood.osgoodModulus B r:=by
  rcases hr.eq_or_lt with rfl|hr
  · have hh:=hv 3 le_rfl
    norm_num only [Real.zero_rpow (by norm_num : (1-1/(3:ℝ))≠0),mul_zero,zero_mul] at hh
    simpa only [Osgood.osgoodModulus_zero,mul_zero] using hh
  · let ℓ:=Real.log (B/r)
    let q:=max 3 ℓ
    have hl:0≤ℓ:=Real.log_nonneg ((one_le_div hr).mpr hrB)
    have hq:3≤q:=le_max_left _ _
    have hq0:0<q:=lt_of_lt_of_le (by norm_num) hq
    have hlq:ℓ≤q:=le_max_right _ _
    have hqbound:q≤3*(1+ℓ):=by
      apply max_le <;> linarith only [hl]
    have he:Real.exp (ℓ/q)≤Real.exp 1:=
      Real.exp_le_exp.mpr ((div_le_one hq0).mpr hlq)
    calc
      v ≤ C*q*r^(1-1/q)*B^(1/q):=hv q hq
      _ = C*q*(r*Real.exp (ℓ/q)):=by rw [mul_assoc (C*q),power_product hB hr]
      _ ≤ C*q*(r*Real.exp 1):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) (mul_nonneg hC hq0.le)
      _ = (C*r*Real.exp 1)*q:=by ring
      _ ≤ (C*r*Real.exp 1)*(3*(1+ℓ)):=mul_le_mul_of_nonneg_left hqbound (by positivity)
      _ = _:=by unfold Osgood.osgoodModulus;dsimp only [ℓ];ring


theorem eq_zero_of_power_derivative {E v:ℝ→ℝ} {B C T:ℝ} (hT:0≤T) (hT1:T≤1)
    (hB:0<B) (hC:0≤C) (hE0:E 0=0)
    (hD:∀t∈Icc (0:ℝ) T,HasDerivAt E (v t) t)
    (hI:IntervalIntegrable v MeasureTheory.volume 0 T)
    (hE:∀t∈Icc (0:ℝ) T,0≤E t∧E t≤B)
    (hv:∀t∈Icc (0:ℝ) T,∀q:ℝ,3≤q→|v t|≤C*q*(E t)^(1-1/q)*B^(1/q)):
    ∀t∈Icc (0:ℝ) T,E t=0:=by
  apply NonlinearOsgoodUniqueness.eq_zero_of_derivative_le_osgood (C:=3*Real.exp 1*C) hT hT1 hB (by positivity) hE0 hD hI
  · intro t ht
    simpa only [Real.norm_of_nonneg (hE t ht).1] using (hE t ht).2
  · intro t ht
    have hh:=le_osgood hB hC (hE t ht).1 (hE t ht).2 (hv t ht)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hE t ht).1] using hh

end EulerLean.Euler.PowerOsgoodEnvelope
