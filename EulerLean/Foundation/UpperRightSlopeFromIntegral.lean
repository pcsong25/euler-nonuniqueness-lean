/-
Genuine upper-right slope control from ALL subinterval integral increments.
This is the literal epsilon/eventual positive difference-quotient meaning
of an upper-right Dini bound, with no differentiability of D and no real
limsup totalization. Actual continuous F supplies temporal integrability
and its local bound BEFORE integral monotonicity. The endpoint T is not
assigned a nonexistent right jet. This is real calculus, not a PDE law.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

noncomputable section
namespace EulerLean.UpperRightSlopeFromIntegral
open Set Filter MeasureTheory
open scoped Topology

theorem eventually_le {D F:ℝ→ℝ} {T t:ℝ} (hF:ContinuousOn F (Icc 0 T))
    (hIntegral:∀a∈Icc (0:ℝ) T,∀b∈Icc a T,D b≤D a+∫s in a..b,F s)
    (ht:t∈Ico (0:ℝ) T) {ε:ℝ} (hε:0<ε):
    ∀ᶠh:ℝ in 𝓝[>] 0,(D (t+h)-D t)/h≤F t+ε:=by
  obtain ⟨δ,hδ,hLocal⟩:=Metric.continuousWithinAt_iff.mp (hF t ⟨ht.1,ht.2.le⟩) ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ht.2))] with h hPos hSmall hTime
  change 0<h at hPos
  change h<δ at hSmall
  change h<T-t at hTime
  have hEnd:t+h∈Icc t T:=⟨by linarith only [hPos],by linarith only [hTime]⟩
  have hsub:Icc t (t+h)⊆Icc (0:ℝ) T:=Icc_subset_Icc ht.1 hEnd.2
  have hFI:IntervalIntegrable F volume t (t+h):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hEnd.1]
    exact hF.mono hsub
  have hBound (u:ℝ) (hu:u∈Icc t (t+h)):F u≤F t+ε:=by
    have hDist:dist u t<δ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith only [hu.2,hSmall]
    have hV:=hLocal (hsub hu) hDist
    rw [Real.dist_eq] at hV
    have hh: F u-F t≤|F u-F t|:=le_abs_self _
    linarith only [hV,hh]
  have hInt:=intervalIntegral.integral_mono_on hEnd.1 hFI
    (intervalIntegrable_const (c:=F t+ε)) hBound
  simp only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hInt
  have hGrowth:=hIntegral t ⟨ht.1,ht.2.le⟩ (t+h) hEnd
  apply (div_le_iff₀ hPos).mpr
  nlinarith only [hGrowth,hInt]

end EulerLean.UpperRightSlopeFromIntegral

namespace EulerLean.UpperRightSlopeFromIntegral
open Set Filter MeasureTheory
open scoped Topology

/-- Positive clock change, with a supplied equality identifying the literal
physical observation. Both interval integrabilities are derived from C0. -/
theorem positive_time_change {D Δ Δp:ℝ→ℝ} {a T C:ℝ} (ha:0<a)
    (hD:ContinuousOn D (Icc 0 T)) (hΔ:ContinuousOn Δ (Icc 0 T))
    (hObservation:∀t∈Icc (0:ℝ) (a*T),Δp t=Δ (t/a))
    (hIntegral:∀u∈Icc (0:ℝ) T,∀v∈Icc u T,
      D v≤D u+C*a*(∫s in u..v,D s+Δ s)):
    let Dp:=fun t=>D (t/a)
    ContinuousOn Dp (Icc 0 (a*T)) ∧ ContinuousOn Δp (Icc 0 (a*T)) ∧
      (∀u∈Icc (0:ℝ) (a*T),∀v∈Icc u (a*T),
        Dp v≤Dp u+C*(∫s in u..v,Dp s+Δp s)) ∧
      (∀t∈Ico (0:ℝ) (a*T),∀ε>0,
        ∀ᶠh:ℝ in 𝓝[>] 0,(Dp (t+h)-Dp t)/h≤C*(Dp t+Δp t)+ε):=by
  dsimp only
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) (a*T)):t/a∈Icc (0:ℝ) T:=by
    exact ⟨div_nonneg ht.1 ha.le,(div_le_iff₀ ha).mpr (by simpa only [mul_comm T] using ht.2)⟩
  have hDC:=hD.comp (continuous_id.div_const a).continuousOn (fun t ht=>hTime t ht)
  have hΔC:ContinuousOn Δp (Icc 0 (a*T)):=
    (hΔ.comp (continuous_id.div_const a).continuousOn (fun t ht=>hTime t ht)).congr hObservation
  have hPhysical (u:ℝ) (hu:u∈Icc (0:ℝ) (a*T)) (v:ℝ) (hv:v∈Icc u (a*T)):
      D (v/a)≤D (u/a)+C*(∫s in u..v,D (s/a)+Δp s):=by
    have hvAll:v∈Icc (0:ℝ) (a*T):=⟨hu.1.trans hv.1,hv.2⟩
    have hCore:v/a∈Icc (u/a) T:=⟨(div_le_div_iff_of_pos_right ha).mpr hv.1,(hTime v hvAll).2⟩
    have hCoreI:IntervalIntegrable (fun s=>D s+Δ s) volume (u/a) (v/a):=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hCore.1]
      exact (hD.add hΔ).mono (Icc_subset_Icc (hTime u hu).1 (hTime v hvAll).2)
    have hPhysicalI:IntervalIntegrable (fun s=>D (s/a)+Δp s) volume u v:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hv.1]
      exact (hDC.add hΔC).mono (Icc_subset_Icc hu.1 hv.2)
    have hEq:(∫s in u..v,D (s/a)+Δp s)=(∫s in u..v,D (s/a)+Δ (s/a)):=by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hv.1] at hs
      change D (s/a)+Δp s=D (s/a)+Δ (s/a)
      rw [hObservation s ⟨hu.1.trans hs.1,hs.2.trans hv.2⟩]
    rw [hEq,intervalIntegral.integral_comp_div (fun s=>D s+Δ s) ha.ne']
    simpa only [smul_eq_mul,mul_assoc] using hIntegral (u/a) (hTime u hu) (v/a) hCore
  refine ⟨hDC,hΔC,hPhysical,?_⟩
  intro t ht ε hε
  apply eventually_le (D:=fun t=>D (t/a)) (F:=fun t=>C*(D (t/a)+Δp t))
    ((hDC.add hΔC).const_mul C) ?_ ht hε
  intro u hu v hv
  simpa only [intervalIntegral.integral_const_mul] using hPhysical u hu v hv

end EulerLean.UpperRightSlopeFromIntegral
