/-
Finite-to-full Wiener energy passage, source PDF87. Actual symmetric
high bands exhaust all physical high modes. Genuine weighted summability
and literal low-mode zero give their true norm limit. Positive weighted
sums are monotone; true interval integrability precedes primary real
monotone convergence of the time integrals. Only after these limits does
the proved finite integrated energy inequality pass to the full norm.
Every energy-limit hypothesis explicitly retains actual summability and
full time integrability; this is generic limit calculus, not a supplied
source lifetime, deformation estimate or completed PDE theorem.
A separate bounded real-tsum measurability/integration helper does not
replace the summability guards in the energy theorems. The actual source
application must derive all its membership, low-mode, integrability and
finite-energy inputs from the SAME material coefficient path.
-/
import EulerLean.Patch.MaterialCorrectedIntegral

noncomputable section
namespace EulerLean.Patch.WienerInfiniteEnergy
open Set Filter MeasureTheory CircularMultiplier WienerFiniteHighBand FourierAnalyticTail
open scoped Topology

theorem frequencySet_tendsto:
    Tendsto frequencySet atTop (atTop:Filter (Finset ℤ)) := by
  apply tendsto_atTop.mpr
  intro s
  apply (eventually_all_finset s).mpr
  intro m hm
  obtain ⟨N,hN⟩:=exists_nat_ge |(m:ℝ)|
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra hmem
  have hh:=abs_lt_of_not_mem_frequencySet hmem
  have hle:(N:ℝ)≤n:=by exact_mod_cast hn
  linarith only [hN,hh,hle]

theorem band_sum_tendsto {ρ:ℝ} {k:ℕ} {f:ℤ→ℂ}
    (hf:Summable (fun m=>weight ρ k m*‖f m‖))
    (hLow:∀m:ℤ,|(m:ℝ)|<2→f m=0):
    Tendsto (fun N:ℕ=>∑m∈band N,weight ρ k m*‖f m‖) atTop (𝓝 (wienerNorm ρ k f)) := by
  have hh:=hf.hasSum.comp frequencySet_tendsto
  have he (N:ℕ):(∑m∈frequencySet N,weight ρ k m*‖f m‖)=
      ∑m∈band N,weight ρ k m*‖f m‖:=by
    rw [band,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hhigh:2≤|(m:ℝ)|
    · rw [if_pos hhigh]
    · rw [if_neg hhigh,hLow m (lt_of_not_ge hhigh),norm_zero,mul_zero]
  simpa only [Function.comp_def,he,wienerNorm] using hh

theorem band_subset {N M:ℕ} (hNM:N≤M):band N⊆band M := by
  intro m hm
  have hh:=(mem_band_iff N m).mp hm
  exact (mem_band_iff M m).mpr ⟨hh.1,hh.2.trans (by exact_mod_cast hNM)⟩

theorem band_sum_monotone (ρ:ℝ) (k:ℕ) (f:ℤ→ℂ):
    Monotone (fun N:ℕ=>∑m∈band N,weight ρ k m*‖f m‖) := by
  intro N M hNM
  exact Finset.sum_le_sum_of_subset_of_nonneg (band_subset hNM)
    (fun m _ _=>mul_nonneg (weight_pos ρ k m).le (norm_nonneg _))

theorem intervalIntegral_band_sum_tendsto {a b:ℝ} (hab:a≤b) (r:ℝ→ℝ) (k:ℕ) (f:ℝ→ℤ→ℂ)
    (hSum:∀t∈Icc a b,Summable (fun m=>weight (r t) k m*‖f t m‖))
    (hLow:∀t∈Icc a b,∀m:ℤ,|(m:ℝ)|<2→f t m=0)
    (hFinite:∀N:ℕ,IntervalIntegrable (fun t=>∑m∈band N,weight (r t) k m*‖f t m‖) volume a b)
    (hFull:IntervalIntegrable (fun t=>wienerNorm (r t) k (f t)) volume a b):
    Tendsto (fun N:ℕ=>∫t in a..b,∑m∈band N,weight (r t) k m*‖f t m‖) atTop
      (𝓝 (∫t in a..b,wienerNorm (r t) k (f t))) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  apply integral_tendsto_of_tendsto_of_monotone (fun N=>(hFinite N).1) hFull.1
    (Eventually.of_forall (fun t=>band_sum_monotone (r t) k (f t)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact band_sum_tendsto (hSum t (Ioc_subset_Icc_self ht)) (hLow t (Ioc_subset_Icc_self ht))

theorem integrated_energy_limit {a b ρ₀ v:ℝ} (hab:a≤b) (z q:ℝ→ℤ→ℂ)
    (hz1:∀t∈Icc a b,Summable (fun m=>weight (ρ₀-v*t) 1 m*‖z t m‖))
    (hz2:∀t∈Icc a b,Summable (fun m=>weight (ρ₀-v*t) 2 m*‖z t m‖))
    (hq1:∀t∈Icc a b,Summable (fun m=>weight (ρ₀-v*t) 1 m*‖q t m‖))
    (hzLow:∀t∈Icc a b,∀m:ℤ,|(m:ℝ)|<2→z t m=0)
    (hqLow:∀t∈Icc a b,∀m:ℤ,|(m:ℝ)|<2→q t m=0)
    (hFiniteD:∀N:ℕ,IntervalIntegrable (fun t=>∑m∈band N,weight (ρ₀-v*t) 2 m*‖z t m‖) volume a b)
    (hFiniteF:∀N:ℕ,IntervalIntegrable (fun t=>WienerMovingRadiusRate.energy (band N) (ρ₀-v*t) (q t)) volume a b)
    (hFullD:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 2 (z t)) volume a b)
    (hFullF:IntervalIntegrable (fun t=>wienerNorm (ρ₀-v*t) 1 (q t)) volume a b)
    (hRate:∀N:ℕ,WienerMovingRadiusRate.energy (band N) (ρ₀-v*b) (z b)+
      ((2/3:ℝ)*v)*(∫t in a..b,∑m∈band N,weight (ρ₀-v*t) 2 m*‖z t m‖)≤
      WienerMovingRadiusRate.energy (band N) (ρ₀-v*a) (z a)+
        ∫t in a..b,WienerMovingRadiusRate.energy (band N) (ρ₀-v*t) (q t)):
    wienerNorm (ρ₀-v*b) 1 (z b)+((2/3:ℝ)*v)*(∫t in a..b,wienerNorm (ρ₀-v*t) 2 (z t))≤
      wienerNorm (ρ₀-v*a) 1 (z a)+∫t in a..b,wienerNorm (ρ₀-v*t) 1 (q t) := by
  have hA:=band_sum_tendsto (hz1 a ⟨le_rfl,hab⟩) (hzLow a ⟨le_rfl,hab⟩)
  have hB:=band_sum_tendsto (hz1 b ⟨hab,le_rfl⟩) (hzLow b ⟨hab,le_rfl⟩)
  have hD:=intervalIntegral_band_sum_tendsto hab (fun t=>ρ₀-v*t) 2 z hz2 hzLow hFiniteD hFullD
  have hF:=intervalIntegral_band_sum_tendsto hab (fun t=>ρ₀-v*t) 1 q hq1 hqLow hFiniteF hFullF
  exact le_of_tendsto_of_tendsto (hB.add (tendsto_const_nhds.mul hD)) (hA.add hF) (Eventually.of_forall hRate)

theorem wiener_norm_intervalIntegrable {a b M:ℝ} (r:ℝ→ℝ) (hr:Continuous r) (k:ℕ) (f:ℝ→ℤ→ℂ)
    (hf:∀m:ℤ,AEStronglyMeasurable (fun t=>f t m) ((volume:Measure ℝ).restrict (uIoc a b)))
    (hBound:∀t∈uIcc a b,wienerNorm (r t) k (f t)≤M):
    IntervalIntegrable (fun t=>wienerNorm (r t) k (f t)) volume a b := by
  have hw (m:ℤ):Measurable (fun t:ℝ=>weight (r t) k m):=by
    unfold weight
    fun_prop
  have hmeas:AEMeasurable (fun t=>wienerNorm (r t) k (f t))
      ((volume:Measure ℝ).restrict (uIoc a b)):=
    AEMeasurable.tsum (fun m=>(hw m).aemeasurable.mul (hf m).aemeasurable.norm)
  apply (intervalIntegrable_const (a:=a) (b:=b) (c:=M)).mono_fun hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have hnonneg:0≤wienerNorm (r t) k (f t):=
    tsum_nonneg (fun m=>mul_nonneg (weight_pos (r t) k m).le (norm_nonneg _))
  simpa only [Real.norm_of_nonneg hnonneg,Real.norm_eq_abs] using
    (hBound t (uIoc_subset_uIcc ht)).trans (le_abs_self M)

end EulerLean.Patch.WienerInfiniteEnergy
