/-
Initial-strip nonlinear bootstrap from genuine INTERIOR energy only,
source PDF87. No full dissipation/forcing integrability at the initial
radius is assumed. On a stopped interval, positive dissipation is first
dropped on actual compact interior subintervals. Actual closed norm
continuity then passes BOTH endpoints to obtain the growth estimate.
Only afterward does genuine first contact remove the stop. Recovering
full initial dissipation integrability is a subsequent positive-integral
limit; it is not silently used here.
-/
import EulerLean.Foundation.IntegratedNonlinearAbsorption
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace EulerLean.InteriorNonlinearBootstrap
open Set Filter MeasureTheory
open scoped Topology

section Source
variable {Q D q:ℝ→ℝ} {T C K Λ η:ℝ} (hT:0≤T) (hC:0≤C) (hK:0≤K)
variable (hΛ:3*C*(K+1)≤Λ) (hQ:ContinuousOn Q (Icc 0 T))
variable (hDI:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→IntervalIntegrable D volume a b)
variable (hqI:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→IntervalIntegrable q volume a b)
variable (hD:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),0≤D t)
variable (hRate:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
  q t≤C*((Q t+η^2)*D t+η^2*(Q t+η^2)))
variable (hEnergy:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→
  Q b+(2/3:ℝ)*(Λ*η^2)*(∫t in a..b,D t)≤Q a+∫t in a..b,q t)
include hT hC hK hΛ hQ hDI hqI hD hRate hEnergy

theorem stopped_closed_growth {s:ℝ} (hs:s∈Icc (0:ℝ) T) (hStop:∀t∈Icc (0:ℝ) s,Q t≤K*η^2):
    Q s≤Q 0+C*(K+1)*η^4*s:=by
  by_cases hz:s=0
  · subst s;simp
  have hspos:0<s:=lt_of_le_of_ne hs.1 (Ne.symm hz)
  let e:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have he:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hepos (n:ℕ):0<e n:=by dsimp only [e];positivity
  have hele (n:ℕ):e n≤1:=by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
    have hn:0≤(n:ℝ):=Nat.cast_nonneg n
    linarith
  let a:ℕ→ℝ:=fun n=>(s/3)*e n
  let b:ℕ→ℝ:=fun n=>s-a n
  have haPos (n:ℕ):0<a n:=mul_pos (by positivity) (hepos n)
  have haCap (n:ℕ):a n≤s/3:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hele n) (by positivity : (0:ℝ)≤s/3)
  have hbPos (n:ℕ):0<b n:=by dsimp only [b];linarith only [haCap n,hspos]
  have hbLt (n:ℕ):b n<s:=by dsimp only [b];linarith only [haPos n]
  have hab (n:ℕ):a n≤b n:=by dsimp only [b];linarith only [haCap n,hspos]
  have haMem (n:ℕ):a n∈Ioo (0:ℝ) T:=⟨haPos n,(hab n).trans_lt ((hbLt n).trans_le hs.2)⟩
  have hbMem (n:ℕ):b n∈Ioo (0:ℝ) T:=⟨hbPos n,(hbLt n).trans_le hs.2⟩
  have hGrowth (n:ℕ):Q (b n)≤Q (a n)+C*(K+1)*η^4*(b n-a n):=by
    have hsub:Icc (a n) (b n)⊆Ioo (0:ℝ) T:=fun t ht=>
      ⟨(haMem n).1.trans_le ht.1,ht.2.trans_lt (hbMem n).2⟩
    have hm:(volume:Measure ℝ).restrict (Icc (a n) (b n))≤volume.restrict (Ioo 0 T):=
      Measure.restrict_mono hsub le_rfl
    exact (IntegratedNonlinearAbsorption.stopped_bound (hab n) hC hK hΛ
      (hDI _ (haMem n) _ (hbMem n) (hab n)) (hqI _ (haMem n) _ (hbMem n) (hab n))
      (hD.filter_mono (ae_mono hm)) (hRate.filter_mono (ae_mono hm))
      (fun t ht=>hStop t ⟨(haMem n).1.le.trans ht.1,ht.2.trans (hbLt n).le⟩)
      (hEnergy _ (haMem n) _ (hbMem n) (hab n))).2
  have haLimit:Tendsto a atTop (𝓝 0):=by simpa only [mul_zero] using he.const_mul (s/3)
  have hbLimit:Tendsto b atTop (𝓝 s):=by simpa only [sub_zero] using tendsto_const_nhds.sub haLimit
  have haQ:Tendsto (fun n=>Q (a n)) atTop (𝓝 (Q 0)):=
    (hQ 0 ⟨le_rfl,hT⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨haLimit,Eventually.of_forall (fun n=>Ioo_subset_Icc_self (haMem n))⟩)
  have hbQ:Tendsto (fun n=>Q (b n)) atTop (𝓝 (Q s)):=
    (hQ s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hbLimit,Eventually.of_forall (fun n=>Ioo_subset_Icc_self (hbMem n))⟩)
  have hRight:Tendsto (fun n=>Q (a n)+C*(K+1)*η^4*(b n-a n)) atTop
      (𝓝 (Q 0+C*(K+1)*η^4*s)):=by
    simpa only [sub_zero] using haQ.add ((hbLimit.sub haLimit).const_mul (C*(K+1)*η^4))
  exact le_of_tendsto_of_tendsto hbQ hRight (Eventually.of_forall hGrowth)

omit hK in
theorem bootstrap {K₀:ℝ} (hη:0<η) (hK₀:0≤K₀) (hKgap:K₀<K)
    (hInitial:Q 0≤K₀*η^2) (hHorizon:C*(K+1)*(η^2*T)<K-K₀):
    ∀t∈Icc (0:ℝ) T,Q t<K*η^2:=by
  have hKn:0≤K:=hK₀.trans hKgap.le
  have hInitialLt:Q 0<K*η^2:=hInitial.trans_lt
    (mul_lt_mul_of_pos_right hKgap (sq_pos_of_pos hη))
  intro t ht
  by_contra hn
  obtain ⟨s,hs,hContact,hPast⟩:=ContinuousSupportStop.exists_first_contact hT hQ hInitialLt
    ⟨t,ht,le_of_not_gt hn⟩
  have hStop:∀u∈Icc (0:ℝ) s,Q u≤K*η^2:=by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with hlt|heq
    · exact (hPast u ⟨hu.1,hlt⟩).le
    · simpa only [heq] using hContact.le
  have hGrowth:=stopped_closed_growth hT hC hKn hΛ hQ hDI hqI hD hRate hEnergy
    ⟨hs.1.le,hs.2⟩ hStop
  have hScaled:=mul_lt_mul_of_pos_right hHorizon (sq_pos_of_pos hη)
  have hTime:=mul_le_mul_of_nonneg_left hs.2 (by positivity : 0≤C*(K+1)*η^4)
  nlinarith only [hGrowth,hInitial,hContact,hScaled,hTime]

end Source
end EulerLean.InteriorNonlinearBootstrap
