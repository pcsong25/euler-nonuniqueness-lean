import EulerLean.Foundation.OutgoingPairConcentrationDecayCost
import EulerLean.Scales.ExteriorClockCostsAE
import EulerLean.Patch.NeutralPairVarianceConcentration

/-!
# The combined companion and remote technical concentration cost

Source PDF24,31--32,41--42. Honest AE caps on the ORIGINAL normalized
A/B/H coefficients are combined without dropping the cross term in the
square of the full Hessian. The primary square-of-sum inequality gives
twice the companion cost plus twice the remote cost. Genuine scalar ASM
and an integrable majorant establish ALL component and budget L1 before
interval monotonicity. The remote clock uses tau*S<=1, never S<=1.

This is a numerical cap consumer, not an actual-field cap producer or a
PDE concentration/variance improvement. In particular m is an arbitrary
nonnegative cap parameter; it is not identified with tau*h^beta here.
Constants contain no variance constant, flow or duration. Original ages,
maps, kernels and clocks are not modified.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OutgoingPairCombinedConcentrationCost
open Set Filter MeasureTheory
open OutgoingPairConcentrationCost Scales Scales.ExteriorClockCosts

private theorem budget_le {A B H Ac Bc Hc Ar Br Hr:ℝ}
    (hH:0≤H) (hLinear:0≤Ac+Bc+Hc+Ar+Br+Hr)
    (hA:A≤Ac+Ar) (hB:B≤Bc+Br) (hHB:H≤Hc+Hr) :
    A+B+H+H^2≤2*(Ac+Bc+Hc+Hc^2)+2*(Ar+Br+Hr+Hr^2) := by
  have hSquare:=pow_le_pow_left₀ hH hHB 2
  have hLin:0≤(Ac+Bc+Hc)+(Ar+Br+Hr):=by simpa only [add_assoc] using hLinear
  have hRegroup:(Ac+Ar)+(Bc+Br)+(Hc+Hr)=(Ac+Bc+Hc)+(Ar+Br+Hr):=by
    rw [add_add_add_comm Ac Ar Bc Br,add_add_add_comm]
  calc
    _≤((Ac+Ar)+(Bc+Br)+(Hc+Hr))+(Hc+Hr)^2:=
      add_le_add (add_le_add (add_le_add hA hB) hHB) hSquare
    _=(Ac+Bc+Hc)+(Ar+Br+Hr)+(Hc+Hr)^2:=by rw [hRegroup]
    _≤(Ac+Bc+Hc)+(Ar+Br+Hr)+2*(Hc^2+Hr^2):=
      add_le_add le_rfl (add_sq_le (a:=Hc) (b:=Hr))
    _≤2*((Ac+Bc+Hc)+(Ar+Br+Hr))+2*(Hc^2+Hr^2):=
      add_le_add (le_mul_of_one_le_left hLin (show (1:ℝ)≤2 by norm_num)) le_rfl
    _=_:=by rw [←mul_add,add_add_add_comm (Ac+Bc+Hc) (Ar+Br+Hr) (Hc^2) (Hr^2),mul_add]

/-- Every full normalized coefficient has genuine L1 before the literal
technical-budget integral is bounded. Actual cap production is separate. -/
theorem bound {q L K S c ap m CA CB CH:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ)
    (hK:1≤K) (hS:0≤S) (hc:0<c) (hc1:c≤1) (hap:0<ap) (hm:0≤m)
    (hCA:0≤CA) (hCB:0≤CB) (hCH:0≤CH) (hTime:tau q L n*S≤1)
    (D:ℝ→ℝ) (hD:ContinuousOn D (Icc (0:ℝ) S))
    (hLower:∀s∈Icc (0:ℝ) S,c*(K+s)≤D s) {A B H:ℝ→ℝ}
    (hAM:AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc 0 S)))
    (hBM:AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 S)))
    (hHM:AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 S)))
    (hNonneg:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 S)),
      0≤A s ∧ 0≤B s ∧ 0≤H s)
    (hCaps:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 S)),
      A s≤32*((D s)^2)⁻¹+tau q L n*(CA*h L^beta q) ∧
      B s≤(6144/ap*((D s)^3)⁻¹+16384*m*((D s)^2)⁻¹+1536*((D s)^4)⁻¹)+
        (tau q L n)^2*(CB*h L^(2*beta q-1)) ∧
      H s≤256*((D s)^3)⁻¹+
        tau q L n*d q L n*(CH*(h L^beta q*R L n^(nu q-3)))) :
    let C:=2*((67360+6144/ap+16384*m)/(c^6*K))+
      2*((CA+CB+CH+CH^2)*h L^beta q)
    0≤C ∧
      Integrable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable B ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>(H s)^2) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (NeutralPairVarianceConcentration.budget A B H)
        ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∫s in 0..S,NeutralPairVarianceConcentration.budget A B H s)≤C := by
  dsimp only
  let Ar:=tau q L n*(CA*h L^beta q)
  let Br:=(tau q L n)^2*(CB*h L^(2*beta q-1))
  let Hr:=tau q L n*d q L n*(CH*(h L^beta q*R L n^(nu q-3)))
  let Cr:=normalizedCost q L n (CA*h L^beta q)
    (CB*h L^(2*beta q-1)) (CH*(h L^beta q*R L n^(nu q-3)))
  have hτ:0<tau q L n:=tau_pos q L n
  have hd:0<d q L n:=d_pos q L n
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hp:0<h L^beta q:=Real.rpow_pos_of_pos (h_pos L) _
  have hpB:0<h L^(2*beta q-1):=Real.rpow_pos_of_pos (h_pos L) _
  have hpR:0<R L n^(nu q-3):=Real.rpow_pos_of_pos (R_pos L n) _
  have hRemote:=Scales.ExteriorClockCostsAE.normalized_integral_bound hq hL n hS hTime
    hCA hCB hCH (tin:=0)
    (A:=fun _=>CA*h L^beta q) (B:=fun _=>CB*h L^(2*beta q-1))
    (H:=fun _=>CH*(h L^beta q*R L n^(nu q-3)))
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (Eventually.of_forall (fun _=>⟨by positivity,by positivity,by positivity⟩))
    (Eventually.of_forall (fun _=>⟨le_rfl,le_rfl,le_rfl⟩))
  have hComp:=OutgoingPairConcentrationDecayCost.bound hK hS hc hc1 hap hm D hD hLower
  let major:ℝ→ℝ:=fun s=>2*companionCost ap m (D s)+2*Cr
  have hMajorI:IntervalIntegrable major volume 0 S:=
    (hComp.1.const_mul 2).add (hRemote.1.const_mul 2)
  have hMajor:Integrable major ((volume:Measure ℝ).restrict (Icc 0 S)):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hMajorI
  have hUpper:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 S)),
      NeutralPairVarianceConcentration.budget A B H s≤major s:=by
    filter_upwards [hNonneg,hCaps,ae_restrict_mem measurableSet_Icc] with s hn hb hs
    have hPos:0<D s:=lt_of_lt_of_le (mul_pos hc (by linarith only [hK,hs.1])) (hLower s hs)
    have hLin:0≤32*((D s)^2)⁻¹+
        (6144/ap*((D s)^3)⁻¹+16384*m*((D s)^2)⁻¹+1536*((D s)^4)⁻¹)+
        256*((D s)^3)⁻¹+Ar+Br+Hr:=by dsimp only [Ar,Br,Hr]; positivity
    have hB:=budget_le hn.2.2 hLin hb.1 hb.2.1 hb.2.2
    have hSquare:(256*((D s)^3)⁻¹)^2=65536*((D s)^6)⁻¹:=by
      norm_num only [mul_pow,inv_pow,←pow_mul]
    simpa only [NeutralPairVarianceConcentration.budget,major,Cr,normalizedCost,
      companionCost,Ar,Br,Hr,hSquare] using hB
  have hBudgetM:AEStronglyMeasurable (NeutralPairVarianceConcentration.budget A B H)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=
    ((hAM.add hBM).add hHM).add (hHM.pow 2)
  have hBudgetN:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 S)),
      0≤NeutralPairVarianceConcentration.budget A B H s:=by
    filter_upwards [hNonneg] with s hn
    exact add_nonneg (add_nonneg (add_nonneg hn.1 hn.2.1) hn.2.2) (sq_nonneg _)
  have hBudgetI:=hMajor.mono_nonneg hBudgetM hBudgetN hUpper
  have hComponent:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 S)),
      A s≤NeutralPairVarianceConcentration.budget A B H s ∧
      B s≤NeutralPairVarianceConcentration.budget A B H s ∧
      H s≤NeutralPairVarianceConcentration.budget A B H s ∧
      (H s)^2≤NeutralPairVarianceConcentration.budget A B H s:=by
    filter_upwards [hNonneg] with s hn
    dsimp only [NeutralPairVarianceConcentration.budget]
    have hh:=sq_nonneg (H s)
    exact ⟨by linarith only [hn.2.1,hn.2.2,hh],by linarith only [hn.1,hn.2.2,hh],
      by linarith only [hn.1,hn.2.1,hh],by linarith only [hn.1,hn.2.1,hn.2.2]⟩
  have hAI:=hBudgetI.mono_nonneg hAM (hNonneg.mono fun _ hn=>hn.1)
    (hComponent.mono fun _ hb=>hb.1)
  have hBI:=hBudgetI.mono_nonneg hBM (hNonneg.mono fun _ hn=>hn.2.1)
    (hComponent.mono fun _ hb=>hb.2.1)
  have hHI:=hBudgetI.mono_nonneg hHM (hNonneg.mono fun _ hn=>hn.2.2)
    (hComponent.mono fun _ hb=>hb.2.2.1)
  have hHHI:=hBudgetI.mono_nonneg (hHM.pow 2) (Eventually.of_forall fun _=>sq_nonneg _)
    (hComponent.mono fun _ hb=>hb.2.2.2)
  have hBudgetII:IntervalIntegrable (NeutralPairVarianceConcentration.budget A B H) volume 0 S:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hBudgetI
  have hIntegral:=intervalIntegral.integral_mono_ae_restrict hS hBudgetII hMajorI hUpper
  have hEval:(∫s in 0..S,major s)=2*(∫s in 0..S,companionCost ap m (D s))+
      2*(∫_s in 0..S,Cr):=by
    exact (intervalIntegral.integral_add (hComp.1.const_mul 2) (hRemote.1.const_mul 2)).trans
      (by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul])
  rw [hEval] at hIntegral
  refine ⟨by positivity,hAI,hBI,hHI,hHHI,hBudgetI,?_⟩
  exact hIntegral.trans (add_le_add (mul_le_mul_of_nonneg_left hComp.2 (by norm_num))
    (mul_le_mul_of_nonneg_left hRemote.2 (by norm_num)))

end EulerLean.Patch.OutgoingPairCombinedConcentrationCost
