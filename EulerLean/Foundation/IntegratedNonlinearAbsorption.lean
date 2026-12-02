import EulerLean.Foundation.ContinuousSupportStop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated nonlinear absorption and a genuine scalar first-contact bootstrap

This is a conditional real-calculus leaf for source PDF87, not an Euler,
contour, analytic-lifetime or source3.4 conclusion. The application must
supply actual full energy inequalities, coefficient-norm continuity, and
genuine time integrability and residual bounds from its SAME actual path.

On a genuinely stopped interval Q<=K*eta^2, the actual integrable residual
q<=C*((Q+eta^2)*D+eta^2*(Q+eta^2)) is bounded by an integrable affine
majorant in D. Only afterward is integral monotonicity used. Choosing
Lambda>=3*C*(K+1) leaves a positive Lambda/3 share of the true dissipation
and gives Q(b)<=Q(a)+C*(K+1)*eta^4*(b-a).

For continuous Q, initial Q(0)<=K0*eta^2<K*eta^2, genuine compact minimum
and IVT construct a first contact if there is one. The proved stopped
estimate contradicts that contact under an explicit PHYSICAL-time horizon
bound on eta^2*T. No stopped-smallness, crossing, assigned derivative or
AC oracle is a conclusion premise. All subinterval bounds follow after
the stop is removed. Nonnegative horizons include T=0. A final lemma
chooses one positive horizon from C,K0,K BEFORE every physical time or
scale; no exponential in T or division by eta is introduced.
-/

noncomputable section
namespace EulerLean.IntegratedNonlinearAbsorption
open Set Filter MeasureTheory

theorem stopped_bound {Q D q:ℝ→ℝ} {a b C K Λ η:ℝ} (hab:a≤b)
    (hC:0≤C) (hK:0≤K) (hΛ:3*C*(K+1)≤Λ)
    (hDI:IntervalIntegrable D volume a b) (hqI:IntervalIntegrable q volume a b)
    (hD:∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc a b),0≤D t)
    (hRate:∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc a b),
      q t≤C*((Q t+η^2)*D t+η^2*(Q t+η^2)))
    (hStop:∀t∈Icc a b,Q t≤K*η^2)
    (hEnergy:Q b+(2/3:ℝ)*(Λ*η^2)*(∫t in a..b,D t)≤Q a+∫t in a..b,q t):
    Q b+(Λ/3)*η^2*(∫t in a..b,D t)≤Q a+C*(K+1)*η^4*(b-a) ∧
      Q b≤Q a+C*(K+1)*η^4*(b-a) := by
  have hMajorI:IntervalIntegrable (fun t=>C*(K+1)*η^2*D t+C*(K+1)*η^4) volume a b:=
    (hDI.const_mul _).add intervalIntegrable_const
  have hMajor:∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc a b),
      q t≤C*(K+1)*η^2*D t+C*(K+1)*η^4:=by
    filter_upwards [hD,hRate,ae_restrict_mem measurableSet_Icc] with t hd hq ht
    have hShift:Q t+η^2≤(K+1)*η^2:=by linarith only [hStop t ht]
    have hOne:=mul_le_mul_of_nonneg_right hShift hd
    have hTwo:=mul_le_mul_of_nonneg_left hShift (sq_nonneg η)
    have hh:=mul_le_mul_of_nonneg_left (add_le_add hOne hTwo) hC
    exact hq.trans (hh.trans_eq (by ring))
  have hInt:=intervalIntegral.integral_mono_ae_restrict hab hqI hMajorI hMajor
  rw [intervalIntegral.integral_add (hDI.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hInt
  simp only [smul_eq_mul] at hInt
  have hID:0≤∫t in a..b,D t:=intervalIntegral.integral_nonneg_of_ae_restrict hab hD
  have hScale:=mul_le_mul_of_nonneg_right hΛ (mul_nonneg (sq_nonneg η) hID)
  have hAbs:Q b+(Λ/3)*η^2*(∫t in a..b,D t)≤Q a+C*(K+1)*η^4*(b-a):=by
    nlinarith only [hEnergy,hInt,hScale]
  have hΛ0:0≤Λ:=(by positivity : 0≤3*C*(K+1)).trans hΛ
  have hRest:0≤(Λ/3)*η^2*(∫t in a..b,D t):=by positivity
  exact ⟨hAbs,by linarith only [hAbs,hRest]⟩

theorem bootstrap {Q D q:ℝ→ℝ} {T C K₀ K Λ η:ℝ} (hT:0≤T) (hη:0<η)
    (hC:0≤C) (hK₀:0≤K₀) (hK:K₀<K) (hΛ:3*C*(K+1)≤Λ)
    (hQ:ContinuousOn Q (Icc 0 T))
    (hDI:IntervalIntegrable D volume 0 T) (hqI:IntervalIntegrable q volume 0 T)
    (hD:∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc 0 T),0≤D t)
    (hRate:∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc 0 T),
      q t≤C*((Q t+η^2)*D t+η^2*(Q t+η^2)))
    (hEnergy:∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
      Q b+(2/3:ℝ)*(Λ*η^2)*(∫t in a..b,D t)≤Q a+∫t in a..b,q t)
    (hInit:Q 0≤K₀*η^2) (hHorizon:C*(K+1)*(η^2*T)<K-K₀):
    (∀t∈Icc (0:ℝ) T,Q t<K*η^2) ∧
      ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
        Q b+(Λ/3)*η^2*(∫t in a..b,D t)≤Q a+C*(K+1)*η^4*(b-a) ∧
          Q b≤Q a+C*(K+1)*η^4*(b-a) := by
  have hK0:0≤K:=hK₀.trans hK.le
  have hInitLt:Q 0<K*η^2:=hInit.trans_lt
    (mul_lt_mul_of_pos_right hK (sq_pos_of_pos hη))
  have hSub {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤T):uIcc a b⊆uIcc (0:ℝ) T:=by
    rw [uIcc_of_le hab,uIcc_of_le hT]
    exact Icc_subset_Icc ha hb
  have hPiece {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤T)
      (hStop:∀t∈Icc a b,Q t≤K*η^2):
      Q b+(Λ/3)*η^2*(∫t in a..b,D t)≤Q a+C*(K+1)*η^4*(b-a) ∧
        Q b≤Q a+C*(K+1)*η^4*(b-a) := by
    have hm:(volume:Measure ℝ).restrict (Icc a b)≤volume.restrict (Icc (0:ℝ) T):=
      Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl
    exact stopped_bound hab hC hK0 hΛ (hDI.mono_set (hSub ha hab hb))
      (hqI.mono_set (hSub ha hab hb)) (hD.filter_mono (ae_mono hm))
      (hRate.filter_mono (ae_mono hm)) hStop
      (hEnergy a ⟨ha,hab.trans hb⟩ b ⟨hab,hb⟩)
  have hStay:∀t∈Icc (0:ℝ) T,Q t<K*η^2:=by
    intro t ht
    by_contra hn
    obtain ⟨S,hS,hContact,hPast⟩:=ContinuousSupportStop.exists_first_contact
      hT hQ hInitLt ⟨t,ht,le_of_not_gt hn⟩
    have hClosed:∀s∈Icc (0:ℝ) S,Q s≤K*η^2:=by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt|heq
      · exact (hPast s ⟨hs.1,hlt⟩).le
      · simpa only [heq] using hContact.le
    have hGrowth:=(hPiece le_rfl hS.1.le hS.2 hClosed).2
    have hScaled:=mul_lt_mul_of_pos_right hHorizon (sq_pos_of_pos hη)
    have hTime:=mul_le_mul_of_nonneg_left hS.2
      (by positivity : 0≤C*(K+1)*η^4)
    simp only [sub_zero] at hGrowth
    nlinarith only [hGrowth,hContact,hInit,hScaled,hTime]
  refine ⟨hStay,?_⟩
  intro a ha b hb
  exact hPiece ha.1 hb.1 hb.2 (fun t ht=>
    (hStay t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩).le)

theorem exists_uniform_horizon {C K₀ K:ℝ} (hC:0≤C) (hK₀:0≤K₀) (hK:K₀<K):
    ∃τ>0,∀s∈Icc (0:ℝ) τ,
      C*(K+1)*s≤(K-K₀)/2 ∧ C*(K+1)*s<K-K₀ := by
  have hK0:0≤K:=hK₀.trans hK.le
  have hDen:0<2*(C*(K+1)+1):=by positivity
  refine ⟨(K-K₀)/(2*(C*(K+1)+1)),div_pos (sub_pos.mpr hK) hDen,?_⟩
  intro s hs
  have hh:=(le_div_iff₀ hDen).mp hs.2
  constructor <;> nlinarith only [hh,hs.1,hK]

end EulerLean.IntegratedNonlinearAbsorption
