import EulerLean.Euler.FixedObservableLimit

/-!
# Positive limiting observation time from the SAME initial datum

A genuine positive fixed signed gap cannot occur at time zero when BOTH
strong L1 limit representatives have the SAME actual AE initial datum.
Their initial tested difference is genuinely AE zero; no lower finite-time
cutoff is assumed. Primary compactness of [0,1], actual moving-time signed
pairing convergence and order-closedness preserve the gap along ONE further
subsequence of the SAME common extraction. This forces the limiting time to
be positive, retaining the original test and both original limit functions.
The uniform-positive-lower-time theorem remains separately available in
FixedObservableLimit and is not altered here.
-/

noncomputable section
namespace EulerLean.Compactness.PositiveObservableTime
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem positive_of_gap {φ ν:Plane→ℝ} {gplus gminus:ℝ→Plane→ℝ}
    (hplus:gplus 0=ᵐ[volume]ν) (hminus:gminus 0=ᵐ[volume]ν)
    {t γ:ℝ} (ht:0≤t) (hγ:0<γ)
    (hgap:γ≤∫x,φ x*(gplus t x-gminus t x)) : 0<t := by
  apply lt_of_le_of_ne ht
  intro heq
  have hz:(fun x↦φ x*(gplus 0 x-gminus 0 x))=ᵐ[volume](0:Plane→ℝ):=by
    filter_upwards [hplus,hminus] with x hx hy
    simp only [hx,hy,sub_self,mul_zero,Pi.zero_apply]
  have hi:(∫x,φ x*(gplus 0 x-gminus 0 x))=0:=by
    simpa only [Pi.zero_apply,integral_zero] using integral_congr_ae hz
  rw [← heq,hi] at hgap
  exact (not_le_of_gt hγ) hgap

theorem exists_gap_subsequence {φ ν:Plane→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ)
    {fplus fminus:ℕ→ℝ→Plane→ℝ} {gplus gminus:ℝ→Plane→ℝ}
    {σ:ℕ→ℕ} (hσ:StrictMono σ)
    (hplus:UniformStrongLpConvergence (fun n↦fplus (σ n)) gplus 1 le_rfl volume)
    (hminus:UniformStrongLpConvergence (fun n↦fminus (σ n)) gminus 1 le_rfl volume)
    (hiplus:gplus 0=ᵐ[volume]ν) (himinus:gminus 0=ᵐ[volume]ν)
    {times:ℕ→ℝ} {γ:ℝ} (hγ:0<γ) (htimes:∀n,times n∈Icc (0:ℝ) 1)
    (hgap:∀n,γ≤∫x,φ x*(fplus (σ n) (times (σ n)) x-fminus (σ n) (times (σ n)) x)) :
    ∃ψ:ℕ→ℕ,StrictMono ψ ∧ StrictMono (fun n↦σ (ψ n)) ∧
      ∃t∈Ioc (0:ℝ) 1,Tendsto (fun n↦times (σ (ψ n))) atTop (𝓝 t) ∧
        (∀n,Integrable (fun x↦φ x*(fplus (σ (ψ n)) (times (σ (ψ n))) x-
          fminus (σ (ψ n)) (times (σ (ψ n))) x)) volume) ∧
        Integrable (fun x↦φ x*(gplus t x-gminus t x)) volume ∧
        Tendsto (fun n↦∫x,φ x*(fplus (σ (ψ n)) (times (σ (ψ n))) x-
          fminus (σ (ψ n)) (times (σ (ψ n))) x)) atTop (𝓝 (∫x,φ x*(gplus t x-gminus t x))) ∧
        γ≤∫x,φ x*(gplus t x-gminus t x) := by
  obtain ⟨t,ht,ψ,hψ,hlim⟩:=isCompact_Icc.tendsto_subseq (fun n↦htimes (σ n))
  let τ:ℕ→Icc (0:ℝ) 1:=fun n↦⟨times (σ (ψ n)),htimes (σ (ψ n))⟩
  have hτ:Tendsto τ atTop (𝓝 (⟨t,ht⟩:Icc (0:ℝ) 1)):=tendsto_subtype_rng.mpr hlim
  obtain ⟨hI,hIg,hconv⟩:=FixedObservableLimit.moving_signed (hφ.memLp_top_of_hasCompactSupport hc volume)
    (hplus.subsequence hψ.tendsto_atTop) (hminus.subsequence hψ.tendsto_atTop) hτ
  have hg:γ≤∫x,φ x*(gplus t x-gminus t x):=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hconv (fun n↦hgap (ψ n))
  exact ⟨ψ,hψ,hσ.comp hψ,t,⟨positive_of_gap hiplus himinus ht.1 hγ hg,ht.2⟩,hlim,hI,hIg,hconv,hg⟩

end EulerLean.Compactness.PositiveObservableTime
