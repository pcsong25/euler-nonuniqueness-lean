import EulerLean.Scales.ExteriorHierarchySums
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Genuine physical-clock exterior concentration costs

Source: PDF page 23 (3.11), page 30 (4.4), and its proof on page 32.
The time scale remains the ORIGINAL tau=d^2/Gamma. Exact hierarchy
identities give the material, Hessian and squared-Hessian costs the radial
powers alpha, 5*alpha and 11*alpha and prefactors h^(beta+1), h^(beta+1)
and h^(beta+4), respectively. No physical interval is replaced by its
potentially large length in normalized time.

Separate nonnegative coefficients CA, CB and CH give the uniform physical
integral bound (CA+CB+CH+CH^2)*h^beta on ANY interval of length at most1.
For actual time functions, honest scalar AE strong measurability and point
bounds prove genuine time L1 BEFORE integral monotonicity. Constant source
suprema are automatically integrable. The numeric64/16/256 corollary refers
to those literal envelopes; it does not assert an actual material PDE bound.

The normalized A+B+H+H^2 cost is exactly the physical four-term cost after
change of variables, with true integrability retained. The starting time
t_in is unchanged, and t_in/tau+s=(t_in+tau*s)/tau preserves the full age.
No material-transport identity, first inequality of (4.3), exterior time
smoothness, source coefficient measurability or full Lemma4.2 is assumed
proved by this scalar conversion leaf.
-/

noncomputable section
namespace EulerLean.Scales.ExteriorClockCosts
open Set MeasureTheory

variable {q L:ℝ}

def physicalCost (q L:ℝ) (n:ℕ) (A B H:ℝ):ℝ:=
  A+tau q L n*B+d q L n*H+tau q L n*(d q L n)^2*H^2

def normalizedCost (q L:ℝ) (n:ℕ) (A B H:ℝ):ℝ:=
  tau q L n*A+(tau q L n)^2*B+tau q L n*d q L n*H+(tau q L n*d q L n*H)^2

theorem material_clock_eq (q L:ℝ) (n:ℕ):
    tau q L n*h L^(2*beta q-1)=h L^(beta q+1)*R L n^alpha q:=by
  rw [tau_eq_exp]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  unfold beta
  ring

theorem hessian_clock_eq (hq:3≤q) (L:ℝ) (n:ℕ):
    d q L n*(h L^beta q*R L n^(nu q-3))=h L^(beta q+1)*R L n^(5*alpha q):=by
  rw [d,nu_eq_two_add_three_alpha hq,rho_eq_one_add_two_alpha hq]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  ring

theorem squared_hessian_clock_eq (hq:3≤q) (L:ℝ) (n:ℕ):
    tau q L n*(d q L n)^2*(h L^beta q*R L n^(nu q-3))^2=
      h L^(beta q+4)*R L n^(11*alpha q):=by
  rw [tau_eq_exp,d_eq_exp,nu_eq_two_add_three_alpha hq,rho_eq_one_add_two_alpha hq]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_nat_mul,←Real.exp_add]
  simp_rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  unfold beta
  ring

theorem gradient_instantaneous_clock_eq (q L:ℝ) (n:ℕ):
    tau q L n*h L^beta q=h L^(2:ℝ)*R L n^alpha q:=by
  rw [tau_eq_exp]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  unfold beta
  ring

theorem hessian_instantaneous_clock_eq (hq:3≤q) (L:ℝ) (n:ℕ):
    tau q L n*d q L n*(h L^beta q*R L n^(nu q-3))=
      h L^(3:ℝ)*R L n^(6*alpha q):=by
  rw [tau_eq_exp,d_eq_exp,nu_eq_two_add_three_alpha hq,rho_eq_one_add_two_alpha hq]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  unfold beta
  ring

theorem h_power_radius_le (hL:0≤L) {s r:ℝ} (hs:0≤s) (hr:0≤r) (n:ℕ):
    h L^(beta q+s)*R L n^r≤h L^beta q:=by
  have hh:h L^s≤1:=by
    rw [h,←Real.exp_mul,Real.exp_le_one_iff]
    nlinarith [mul_nonneg hL hs]
  have hR:=ExteriorHierarchySums.radius_power_le_one hL hr n
  have hprod:h L^s*R L n^r≤1:=by
    calc
      _ ≤ 1*1:=mul_le_mul hh hR (Real.rpow_pos_of_pos (R_pos L n) _).le (by norm_num)
      _ = 1:=one_mul _
  rw [Real.rpow_add (h_pos L)]
  have hb:=mul_le_mul_of_nonneg_left hprod (Real.rpow_pos_of_pos (h_pos L) (beta q)).le
  simpa only [mul_assoc,mul_one] using hb

theorem clock_bounds (hq:3≤q) (hL:0≤L) (n:ℕ):
    tau q L n*h L^(2*beta q-1)≤h L^beta q ∧
    d q L n*(h L^beta q*R L n^(nu q-3))≤h L^beta q ∧
    tau q L n*(d q L n)^2*(h L^beta q*R L n^(nu q-3))^2≤h L^beta q:=by
  have ha:0<alpha q:=alpha_pos hq
  rw [material_clock_eq,hessian_clock_eq hq,squared_hessian_clock_eq hq]
  exact ⟨h_power_radius_le hL (by norm_num) ha.le n,
    h_power_radius_le hL (by norm_num) (by positivity) n,
    h_power_radius_le hL (by norm_num) (by positivity) n⟩

theorem cost_bound (hq:3≤q) (hL:0≤L) (n:ℕ) {CA CB CH A B H:ℝ}
    (hCB:0≤CB) (hCH:0≤CH) (hH:0≤H)
    (hAB:A≤CA*h L^beta q) (hBB:B≤CB*h L^(2*beta q-1))
    (hHB:H≤CH*(h L^beta q*R L n^(nu q-3))):
    physicalCost q L n A B H≤(CA+CB+CH+CH^2)*h L^beta q:=by
  obtain ⟨hMat,hHess,hSquare⟩:=clock_bounds hq hL n
  have ht:0≤tau q L n:=(tau_pos q L n).le
  have hd:0≤d q L n:=(d_pos q L n).le
  have h1:tau q L n*B≤CB*h L^beta q:=by
    calc
      _ ≤ tau q L n*(CB*h L^(2*beta q-1)):=mul_le_mul_of_nonneg_left hBB ht
      _ = CB*(tau q L n*h L^(2*beta q-1)):=by ring
      _ ≤ CB*h L^beta q:=mul_le_mul_of_nonneg_left hMat hCB
  have h2:d q L n*H≤CH*h L^beta q:=by
    calc
      _ ≤ d q L n*(CH*(h L^beta q*R L n^(nu q-3))):=mul_le_mul_of_nonneg_left hHB hd
      _ = CH*(d q L n*(h L^beta q*R L n^(nu q-3))):=by ring
      _ ≤ CH*h L^beta q:=mul_le_mul_of_nonneg_left hHess hCH
  have h3:tau q L n*(d q L n)^2*H^2≤CH^2*h L^beta q:=by
    calc
      _ ≤ tau q L n*(d q L n)^2*(CH*(h L^beta q*R L n^(nu q-3)))^2:=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hHB 2) (mul_nonneg ht (sq_nonneg _))
      _ = CH^2*(tau q L n*(d q L n)^2*(h L^beta q*R L n^(nu q-3))^2):=by ring
      _ ≤ CH^2*h L^beta q:=mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)
  dsimp only [physicalCost]
  nlinarith only [hAB,h1,h2,h3]

theorem normalized_cost_eq (q L:ℝ) (n:ℕ) (A B H:ℝ):
    normalizedCost q L n A B H=tau q L n*physicalCost q L n A B H:=by
  dsimp only [normalizedCost,physicalCost]
  ring


theorem integrated_cost_bound (hq:3≤q) (hL:0≤L) (n:ℕ) {a b CA CB CH:ℝ}
    (hab:a≤b) (hlen:b-a≤1) (hCA:0≤CA) (hCB:0≤CB) (hCH:0≤CH)
    {A B H:ℝ→ℝ}
    (hAM:AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc a b)))
    (hBM:AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc a b)))
    (hHM:AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc a b)))
    (hNonneg:∀t∈Icc a b,0≤A t ∧ 0≤B t ∧ 0≤H t)
    (hBound:∀t∈Icc a b,A t≤CA*h L^beta q ∧ B t≤CB*h L^(2*beta q-1) ∧
      H t≤CH*(h L^beta q*R L n^(nu q-3))):
    IntervalIntegrable (fun t=>physicalCost q L n (A t) (B t) (H t)) volume a b ∧
      (∫t in a..b,physicalCost q L n (A t) (B t) (H t))≤(CA+CB+CH+CH^2)*h L^beta q:=by
  have hc:0≤(CA+CB+CH+CH^2)*h L^beta q:=mul_nonneg (by positivity)
    (Real.rpow_pos_of_pos (h_pos L) _).le
  have hUpper (t:ℝ) (ht:t∈Icc a b):physicalCost q L n (A t) (B t) (H t)≤
      (CA+CB+CH+CH^2)*h L^beta q:=
    cost_bound hq hL n hCB hCH (hNonneg t ht).2.2
      (hBound t ht).1 (hBound t ht).2.1 (hBound t ht).2.2
  have hLower (t:ℝ) (ht:t∈Icc a b):0≤physicalCost q L n (A t) (B t) (H t):=by
    obtain ⟨ha,hb,hh⟩:=hNonneg t ht
    have hτ:0<tau q L n:=tau_pos q L n
    have hd:0<d q L n:=d_pos q L n
    dsimp only [physicalCost]
    positivity
  have hCM:AEStronglyMeasurable (fun t=>physicalCost q L n (A t) (B t) (H t))
      ((volume:Measure ℝ).restrict (Icc a b)):=by
    exact ((hAM.add (hBM.const_mul _)).add (hHM.const_mul _)).add ((hHM.pow 2).const_mul _)
  have hConst:IntegrableOn (fun _ :ℝ=>(CA+CB+CH+CH^2)*h L^beta q) (Icc a b) volume:=
    integrableOn_const measure_Icc_lt_top.ne
  have hCIon:IntegrableOn (fun t=>physicalCost q L n (A t) (B t) (H t)) (Icc a b) volume:=by
    apply hConst.mono' hCM
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hLower t ht)]
    exact hUpper t ht
  have hCI:IntervalIntegrable (fun t=>physicalCost q L n (A t) (B t) (H t)) volume a b:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hCIon
  have hInt:=intervalIntegral.integral_mono_ae_restrict hab hCI intervalIntegrable_const
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht=>hUpper t ht))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hInt
  refine ⟨hCI,hInt.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hlen hc).trans_eq (one_mul _)

theorem constant_integrated_cost_bound (hq:3≤q) (hL:0≤L) (n:ℕ) {a b CA CB CH A B H:ℝ}
    (hab:a≤b) (hlen:b-a≤1) (hCA:0≤CA) (hCB:0≤CB) (hCH:0≤CH)
    (hA:0≤A) (hB:0≤B) (hH:0≤H)
    (hAB:A≤CA*h L^beta q) (hBB:B≤CB*h L^(2*beta q-1))
    (hHB:H≤CH*(h L^beta q*R L n^(nu q-3))):
    IntervalIntegrable (fun _:ℝ=>physicalCost q L n A B H) volume a b ∧
      (∫_t in a..b,physicalCost q L n A B H)≤(CA+CB+CH+CH^2)*h L^beta q:=
  integrated_cost_bound hq hL n hab hlen hCA hCB hCH
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _=>⟨hA,hB,hH⟩) (fun _ _=>⟨hAB,hBB,hHB⟩)

theorem envelope_integrated_cost_bound (hq:3≤q) (hL:0≤L) (n:ℕ) {T:ℝ}
    (hT:0≤T) (hT1:T≤1):
    IntervalIntegrable (fun _:ℝ=>physicalCost q L n (64*h L^beta q) (16*h L^(2*beta q-1))
      (256*(h L^beta q*R L n^(nu q-3)))) volume 0 T ∧
    (∫_t in 0..T,physicalCost q L n (64*h L^beta q) (16*h L^(2*beta q-1))
      (256*(h L^beta q*R L n^(nu q-3))))≤65872*h L^beta q:=by
  have hE:0<h L^beta q:=Real.rpow_pos_of_pos (h_pos L) _
  have hB:0<h L^(2*beta q-1):=Real.rpow_pos_of_pos (h_pos L) _
  have hH:0<R L n^(nu q-3):=Real.rpow_pos_of_pos (R_pos L n) _
  have hh:=constant_integrated_cost_bound (CA:=64) (CB:=16) (CH:=256)
    hq hL n hT (by simpa only [sub_zero] using hT1) (by norm_num) (by norm_num) (by norm_num)
    (show 0≤64*h L^beta q by positivity) (show 0≤16*h L^(2*beta q-1) by positivity)
    (show 0≤256*(h L^beta q*R L n^(nu q-3)) by positivity) le_rfl le_rfl le_rfl
  norm_num only [show (64:ℝ)+16+256+256^2=65872 by norm_num] at hh
  exact hh

theorem normalized_integral_eq (q L:ℝ) (n:ℕ) (A B H:ℝ→ℝ) (tin S:ℝ)
    (hI:IntervalIntegrable (fun t=>physicalCost q L n (A t) (B t) (H t))
      volume tin (tin+tau q L n*S)):
    IntervalIntegrable (fun s=>normalizedCost q L n
      (A (tin+tau q L n*s)) (B (tin+tau q L n*s)) (H (tin+tau q L n*s))) volume 0 S ∧
    (∫s in 0..S,normalizedCost q L n (A (tin+tau q L n*s))
      (B (tin+tau q L n*s)) (H (tin+tau q L n*s)))=
      ∫t in tin..tin+tau q L n*S,physicalCost q L n (A t) (B t) (H t):=by
  have hτ:tau q L n≠0:=(tau_pos q L n).ne'
  have hShift:IntervalIntegrable (fun s=>physicalCost q L n (A (tin+s)) (B (tin+s)) (H (tin+s)))
      volume 0 (tau q L n*S):=by
    simpa only [sub_self,add_sub_cancel_left] using hI.comp_add_left tin
  have hBase:IntervalIntegrable (fun s=>physicalCost q L n (A (tin+tau q L n*s))
      (B (tin+tau q L n*s)) (H (tin+tau q L n*s))) volume 0 S:=by
    simpa [hτ] using hShift.comp_mul_left (c:=tau q L n)
  have he:(fun s=>normalizedCost q L n (A (tin+tau q L n*s))
      (B (tin+tau q L n*s)) (H (tin+tau q L n*s)))=
      fun s=>tau q L n*physicalCost q L n (A (tin+tau q L n*s))
        (B (tin+tau q L n*s)) (H (tin+tau q L n*s)):=by
    funext s
    exact normalized_cost_eq q L n _ _ _
  constructor
  · rw [he]
    exact hBase.const_mul _
  · rw [he,intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero,add_zero] using
      (intervalIntegral.smul_integral_comp_add_mul
        (fun t=>physicalCost q L n (A t) (B t) (H t)) (tau q L n) tin (a:=0) (b:=S))

theorem elapsed_age_eq (q L:ℝ) (n:ℕ) (tin s:ℝ):
    tin/tau q L n+s=(tin+tau q L n*s)/tau q L n:=by
  field_simp [(tau_pos q L n).ne']

end EulerLean.Scales.ExteriorClockCosts
