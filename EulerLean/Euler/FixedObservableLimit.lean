import EulerLean.Euler.TransportConvergence
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Sequences

/-!
# The SAME fixed signed observable survives moving physical times

Source PDF67, final passage in Proposition6.1. A genuine bounded real
observable defines the primary Holder continuous linear pairing on ACTUAL
real L1 classes. Both tested integrabilities precede its integral identity.
Actual uniform strong L1 convergence and continuity of the SAME limit path
therefore give convergence of the ORIGINAL tested integrals at moving times.

The signed two-branch theorem uses the SAME fixed test before all indices.
Actual compactness of the physical time interval supplies one further strict
subsequence, composed with the supplied common extraction. The two limits,
the test and signed gap never change. The original positive lower time bound
proves positivity of the limiting time, and the actual lower gap passes by
order-closedness. No crossing, new index-dependent test, observable convergence
or limiting gap is assumed. This is an analytic final-passage leaf; the full
Euler compactness hypotheses must still be discharged separately.
-/

noncomputable section
namespace EulerLean.Compactness
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem UniformStrongLpConvergence.subsequence {E:Type*} [NormedAddCommGroup E]
    {f:ℕ→ℝ→Plane→E} {g:ℝ→Plane→E} {p:ℝ≥0∞} {hp:1≤p} {μ:Measure Plane}
    (h:UniformStrongLpConvergence f g p hp μ) {σ:ℕ→ℕ} (hσ:Tendsto σ atTop atTop) :
    UniformStrongLpConvergence (fun n↦f (σ n)) g p hp μ := by
  refine ⟨fun n↦h.sequence_path (σ n),h.limit_path,?_⟩
  intro ε hε
  exact hσ.eventually (h.uniform ε hε)

end EulerLean.Compactness
namespace EulerLean.Compactness.FixedObservableLimit
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- The actual bounded observable acting on the original real L1 classes. -/
def functional {φ:Plane→ℝ} (hφ:MemLp φ ⊤ volume) : Lp ℝ 1 (volume:Measure Plane) →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (volume:Measure Plane) ⊤ 1 (hφ.toLp φ)

theorem integrable_test {φ f:Plane→ℝ} (hφ:MemLp φ ⊤ volume) (hf:MemLp f 1 volume) :
    Integrable (fun x↦φ x*f x) volume := hφ.integrable_mul hf

theorem functional_apply {φ f:Plane→ℝ} (hφ:MemLp φ ⊤ volume) (hf:MemLp f 1 volume) :
    functional hφ (hf.toLp f)=∫x,φ x*f x := by
  rw [functional,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp,hf.coeFn_toLp] with x hx hy
  simp only [hx,hy,ContinuousLinearMap.lsmul_apply,smul_eq_mul]

theorem moving_time {φ:Plane→ℝ} (hφ:MemLp φ ⊤ volume)
    {f:ℕ→ℝ→Plane→ℝ} {g:ℝ→Plane→ℝ}
    (h:UniformStrongLpConvergence f g 1 le_rfl volume)
    {τ:ℕ→Icc (0:ℝ) 1} {t:Icc (0:ℝ) 1} (hτ:Tendsto τ atTop (𝓝 t)) :
    (∀n,Integrable (fun x↦φ x*f n (τ n) x) volume) ∧
      Integrable (fun x↦φ x*g t x) volume ∧
      Tendsto (fun n↦∫x,φ x*f n (τ n) x) atTop (𝓝 (∫x,φ x*g t x)) := by
  refine ⟨fun n↦integrable_test hφ ((h.sequence_path n).memLp (τ n) (τ n).property),
    integrable_test hφ (h.limit_path.memLp t t.property),?_⟩
  have hc:=h.tendstoUniformly.tendsto_comp h.limit_path.continuous.continuousAt hτ
  have he:=(functional hφ).continuous.continuousAt.tendsto.comp hc
  simpa only [Function.comp_def,functional_apply] using he


theorem integral_sub_test {φ f g:Plane→ℝ} (hφ:MemLp φ ⊤ volume)
    (hf:MemLp f 1 volume) (hg:MemLp g 1 volume) :
    (∫x,φ x*(f x-g x))=(∫x,φ x*f x)-(∫x,φ x*g x) := by
  simp only [mul_sub]
  exact integral_sub (integrable_test hφ hf) (integrable_test hφ hg)

theorem moving_signed {φ:Plane→ℝ} (hφ:MemLp φ ⊤ volume)
    {fplus fminus:ℕ→ℝ→Plane→ℝ} {gplus gminus:ℝ→Plane→ℝ}
    (hplus:UniformStrongLpConvergence fplus gplus 1 le_rfl volume)
    (hminus:UniformStrongLpConvergence fminus gminus 1 le_rfl volume)
    {τ:ℕ→Icc (0:ℝ) 1} {t:Icc (0:ℝ) 1} (hτ:Tendsto τ atTop (𝓝 t)) :
    (∀n,Integrable (fun x↦φ x*(fplus n (τ n) x-fminus n (τ n) x)) volume) ∧
      Integrable (fun x↦φ x*(gplus t x-gminus t x)) volume ∧
      Tendsto (fun n↦∫x,φ x*(fplus n (τ n) x-fminus n (τ n) x)) atTop
        (𝓝 (∫x,φ x*(gplus t x-gminus t x))) := by
  have hp:=moving_time hφ hplus hτ
  have hm:=moving_time hφ hminus hτ
  refine ⟨fun n↦integrable_test hφ (((hplus.sequence_path n).memLp (τ n) (τ n).property).sub
      ((hminus.sequence_path n).memLp (τ n) (τ n).property)),
    integrable_test hφ ((hplus.limit_path.memLp t t.property).sub (hminus.limit_path.memLp t t.property)),?_⟩
  have he (n:ℕ):
      (∫x,φ x*(fplus n (τ n) x-fminus n (τ n) x))=
        (∫x,φ x*fplus n (τ n) x)-(∫x,φ x*fminus n (τ n) x):=
    integral_sub_test hφ ((hplus.sequence_path n).memLp (τ n) (τ n).property)
      ((hminus.sequence_path n).memLp (τ n) (τ n).property)
  have hel:(∫x,φ x*(gplus t x-gminus t x))=(∫x,φ x*gplus t x)-(∫x,φ x*gminus t x):=
    integral_sub_test hφ (hplus.limit_path.memLp t t.property) (hminus.limit_path.memLp t t.property)
  simpa only [he,hel] using hp.2.2.sub hm.2.2

theorem exists_gap_subsequence {φ:Plane→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ)
    {fplus fminus:ℕ→ℝ→Plane→ℝ} {gplus gminus:ℝ→Plane→ℝ}
    {σ:ℕ→ℕ} (hσ:StrictMono σ)
    (hplus:UniformStrongLpConvergence (fun n↦fplus (σ n)) gplus 1 le_rfl volume)
    (hminus:UniformStrongLpConvergence (fun n↦fminus (σ n)) gminus 1 le_rfl volume)
    {times:ℕ→ℝ} {t₀ γ:ℝ} (ht₀:0<t₀) (htimes:∀n,times n∈Icc t₀ 1)
    (hgap:∀n,γ≤∫x,φ x*(fplus (σ n) (times (σ n)) x-fminus (σ n) (times (σ n)) x)) :
    ∃ψ:ℕ→ℕ,StrictMono ψ ∧ StrictMono (fun n↦σ (ψ n)) ∧
      ∃t∈Icc t₀ 1,0<t ∧ Tendsto (fun n↦times (σ (ψ n))) atTop (𝓝 t) ∧
        (∀n,Integrable (fun x↦φ x*(fplus (σ (ψ n)) (times (σ (ψ n))) x-
          fminus (σ (ψ n)) (times (σ (ψ n))) x)) volume) ∧
        Integrable (fun x↦φ x*(gplus t x-gminus t x)) volume ∧
        Tendsto (fun n↦∫x,φ x*(fplus (σ (ψ n)) (times (σ (ψ n))) x-
          fminus (σ (ψ n)) (times (σ (ψ n))) x)) atTop (𝓝 (∫x,φ x*(gplus t x-gminus t x))) ∧
        γ≤∫x,φ x*(gplus t x-gminus t x) := by
  obtain ⟨t,ht,ψ,hψ,hlim⟩:=isCompact_Icc.tendsto_subseq (fun n↦htimes (σ n))
  have ht':t∈Icc (0:ℝ) 1:=⟨ht₀.le.trans ht.1,ht.2⟩
  let τ:ℕ→Icc (0:ℝ) 1:=fun n↦⟨times (σ (ψ n)),ht₀.le.trans (htimes (σ (ψ n))).1,
    (htimes (σ (ψ n))).2⟩
  have hτ:Tendsto τ atTop (𝓝 (⟨t,ht'⟩:Icc (0:ℝ) 1)):=tendsto_subtype_rng.mpr hlim
  obtain ⟨hI,hIg,hconv⟩:=moving_signed (hφ.memLp_top_of_hasCompactSupport hc volume)
    (hplus.subsequence hψ.tendsto_atTop) (hminus.subsequence hψ.tendsto_atTop) hτ
  refine ⟨ψ,hψ,hσ.comp hψ,t,ht,ht₀.trans_le ht.1,hlim,hI,hIg,hconv,?_⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hconv (fun n↦hgap (ψ n))

end EulerLean.Compactness.FixedObservableLimit
