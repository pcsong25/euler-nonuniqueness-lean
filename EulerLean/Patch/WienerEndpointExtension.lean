/-
Endpoint membership and a.e.-bounded full-norm integration used after the
actual source interior estimates. Genuine finite sums extend by continuity
before their bounded positive series is summed at the endpoints. The
integration helper retains actual coefficient measurability and an a.e.
majorant; it does not assert any PDE, endpoint jet or energy law.
-/
import EulerLean.Patch.WienerInfiniteEnergy

noncomputable section
namespace EulerLean.Patch.WienerEndpointExtension
open Set Filter MeasureTheory CircularMultiplier
open scoped Topology

theorem closed_summability_bound {T σ M:ℝ} (hT:0<T) (k:ℕ) (f:ℝ→ℤ→ℂ)
    (hf:∀m:ℤ,ContinuousOn (fun t=>f t m) (Icc 0 T))
    (hSum:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight σ k m*‖f t m‖))
    (hBound:∀t∈Ioo (0:ℝ) T,wienerNorm σ k (f t)≤M):
    ∀t∈Icc (0:ℝ) T,Summable (fun m=>weight σ k m*‖f t m‖) ∧ wienerNorm σ k (f t)≤M:=by
  have hClosure:closure (Ioo (0:ℝ) T)=Icc 0 T:=closure_Ioo hT.ne
  have hFinite (s:Finset ℤ) (t:ℝ) (ht:t∈Icc (0:ℝ) T):∑m∈s,weight σ k m*‖f t m‖≤M:=by
    have hC:ContinuousOn (fun u=>∑m∈s,weight σ k m*‖f u m‖) (Icc 0 T):=
      continuousOn_finsetSum s (fun m _=>(hf m).norm.const_mul _)
    refine le_on_closure (s:=Ioo (0:ℝ) T)
      (f:=fun u=>∑m∈s,weight σ k m*‖f u m‖) (g:=fun _:ℝ=>M) ?_
      (by simpa only [hClosure] using hC) continuousOn_const (by simpa only [hClosure] using ht)
    intro u hu
    exact ((hSum u hu).sum_le_tsum s (fun m _=>mul_nonneg (weight_pos σ k m).le (norm_nonneg _))).trans (hBound u hu)
  intro t ht
  have hn:0≤(fun m=>weight σ k m*‖f t m‖):=fun m=>mul_nonneg (weight_pos σ k m).le (norm_nonneg _)
  exact ⟨summable_of_sum_le hn (fun s=>hFinite s t ht),Real.tsum_le_of_sum_le hn (fun s=>hFinite s t ht)⟩

theorem wiener_norm_intervalIntegrable_ae {a b M:ℝ} (r:ℝ→ℝ) (hr:Continuous r) (k:ℕ) (f:ℝ→ℤ→ℂ)
    (hf:∀m:ℤ,AEStronglyMeasurable (fun t=>f t m) ((volume:Measure ℝ).restrict (uIoc a b)))
    (hBound:∀ᵐt∂((volume:Measure ℝ).restrict (uIoc a b)),wienerNorm (r t) k (f t)≤M):
    IntervalIntegrable (fun t=>wienerNorm (r t) k (f t)) volume a b:=by
  have hw (m:ℤ):Measurable (fun t:ℝ=>weight (r t) k m):=by unfold weight;fun_prop
  have hmeas:AEMeasurable (fun t=>wienerNorm (r t) k (f t))
      ((volume:Measure ℝ).restrict (uIoc a b)):=
    AEMeasurable.tsum (fun m=>(hw m).aemeasurable.mul (hf m).aemeasurable.norm)
  apply (intervalIntegrable_const (a:=a) (b:=b) (c:=M)).mono_fun hmeas.aestronglyMeasurable
  filter_upwards [hBound] with t ht
  have hn:0≤wienerNorm (r t) k (f t):=tsum_nonneg (fun m=>mul_nonneg (weight_pos (r t) k m).le (norm_nonneg _))
  simpa only [Real.norm_of_nonneg hn,Real.norm_eq_abs] using ht.trans (le_abs_self M)

end EulerLean.Patch.WienerEndpointExtension
