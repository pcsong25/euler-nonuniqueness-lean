import EulerLean.Euler.CompactConvolutionLp
import EulerLean.Euler.MollifierApproximation
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Genuine strong finite-Lp convergence of the actual normalized mollifiers

Source PDF86–87, the rough spatial integration-by-parts passage. PRIMARY
continuous measure-preserving composition proves strong translation
continuity of EVERY actual finite-Lp function, without continuity or a
compact carrier for that function. The real exponent is finite and at least
one. The target is any explicitly complete real normed space, including
operator-valued weak Jacobians.

Joint AE measurability of the actual translated increments precedes the
RAW integral Minkowski inequality. Each translated norm is genuinely finite
before its real value is used. The normalized nonnegative kernel then
averages small translation errors with coefficient one; both pointwise
Bochner integrals are genuine before their difference is identified.

The existing fixed smooth normalized bump sequence has shrinking actual
supports. This derives strong convergence in each finite Lp, with actual
membership of every convolved function, rather than assuming a smoothing
or derivative-convergence certificate. No PDE, derivative, compact support,
pointwise continuity, or boundedness of the original function is supplied.
Only already audited production Minkowski is reused; no private proof is
imported or adapted here. Rough energy testing remains a separate step.
-/

noncomputable section
namespace EulerLean.Euler.MollifierStrongLp
open Set Filter MeasureTheory CompactConvolutionLp
open scoped Topology ENNReal Convolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_translation_class {p : ℝ≥0∞} (hp : 1≤p) (hpf : p≠⊤)
    {f : Plane → E} (hf : MemLp f p volume) :
    let : Fact (1≤p) := ⟨hp⟩
    Continuous (fun y : Plane =>
      (hf.comp_measurePreserving (measurePreserving_add_right volume (-y))).toLp (fun x => f (x-y))) := by
  let : Fact (1≤p) := ⟨hp⟩
  let S (y : Plane) : C(Plane,Plane) := ⟨fun x => x-y,continuous_id.sub continuous_const⟩
  have hS : Continuous S := (⟨fun z : Plane×Plane => z.2-z.1,by fun_prop⟩ : C(Plane×Plane,Plane)).curry.continuous
  have hc := (continuous_const : Continuous (fun _ : Plane => hf.toLp f)).compMeasurePreservingLp hS
    (fun y => (show MeasurePreserving (S y) volume volume by exact measurePreserving_add_right volume (-y))) hpf
  exact hc

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem translation_small {p : ℝ≥0∞} (hp : 1≤p) (hpf : p≠⊤)
    {f : Plane → E} (hf : MemLp f p volume) {ε : ℝ} (hε : 0<ε) :
    ∃δ>0,∀ y : Plane,‖y‖<δ → (eLpNorm (fun x => f (x-y)-f x) p volume).toReal<ε := by
  let : Fact (1≤p) := ⟨hp⟩
  let F (y : Plane) := (hf.comp_measurePreserving (measurePreserving_add_right volume (-y))).toLp (fun x => f (x-y))
  have hc : Continuous F := continuous_translation_class hp hpf hf
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hd := hh (show dist y 0<δ by simpa only [dist_zero_right] using hy)
  change dist (F y) (F 0)<ε at hd
  rw [dist_eq_norm] at hd
  have he : F y-F 0 =
      ((hf.comp_measurePreserving (measurePreserving_add_right volume (-y))).sub hf).toLp (fun x=>f (x-y)-f x) := by
    rw [←MemLp.toLp_sub]
    apply MemLp.toLp_congr
    filter_upwards [] with x
    simp only [Pi.sub_apply,sub_zero]
  rw [he,Lp.norm_toLp] at hd
  exact hd

theorem norm_error_le {p : ℝ} (hp : 1≤p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ρ : Plane → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (hpos : ∀y,0≤ρ y) (hmass : (∫y,ρ y)=1) {ε : ℝ} (hε : 0≤ε)
    (hsmall : ∀y,ρ y≠0 → (eLpNorm (fun x=>f (x-y)-f x) (ENNReal.ofReal p) volume).toReal≤ε) :
    MemLp (fun x=>convolve ρ f x-f x) (ENNReal.ofReal p) volume ∧
      (eLpNorm (fun x=>convolve ρ f x-f x) (ENNReal.ofReal p) volume).toReal≤ε := by
  have hp' : 1≤ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hrI : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hc
  let G : Plane×Plane → E := fun z=>ρ z.2 • (f (z.1-z.2)-f z.1)
  have hG : AEStronglyMeasurable G ((volume : Measure Plane).prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : Plane×Plane => ρ z.2 • f (z.1-z.2))
        ((volume : Measure Plane).prod volume) := hρ.continuous.aestronglyMeasurable.convolution_integrand
      (ContinuousLinearMap.lsmul ℝ ℝ) hf.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Plane×Plane => ρ z.2 • f z.1)
        ((volume : Measure Plane).prod volume) :=
      hρ.continuous.aestronglyMeasurable.comp_snd.smul hf.aestronglyMeasurable.comp_fst
    exact (h1.sub h2).congr (Eventually.of_forall fun z => by
      simp only [G,Pi.sub_apply,smul_sub])
  have hshift (y : Plane) : MemLp (fun x=>f (x-y)-f x) (ENNReal.ofReal p) volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right volume (-y))).sub hf
  have hsection (y : Plane) : eLpNorm (fun x=>G (x,y)) (ENNReal.ofReal p) volume≤‖ρ y‖ₑ*ENNReal.ofReal ε := by
    change eLpNorm (ρ y • (fun x=>f (x-y)-f x)) (ENNReal.ofReal p) volume≤_
    rw [eLpNorm_const_smul]
    by_cases hy : ρ y=0
    · simp only [hy,enorm_zero,zero_mul,le_rfl]
    · apply mul_le_mul le_rfl ?_ bot_le bot_le
      rw [←ENNReal.ofReal_toReal (hshift y).eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (hsmall y hy)
  have hraw : eLpNorm (fun x=>∫y,G (x,y)) (ENNReal.ofReal p) volume≤ENNReal.ofReal ε := by
    calc
      _ ≤ ∫⁻y,eLpNorm (fun x=>G (x,y)) (ENNReal.ofReal p) volume := eLpNorm_integral_le_lintegral_eLpNorm hp hG
      _ ≤ ∫⁻y,‖ρ y‖ₑ*ENNReal.ofReal ε := lintegral_mono hsection
      _ = (∫⁻y,‖ρ y‖ₑ)*ENNReal.ofReal ε := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ε := by
        rw [←ofReal_integral_norm_eq_lintegral_enorm hrI]
        have hn : (∫y,‖ρ y‖)=1 := by simpa only [Real.norm_of_nonneg (hpos _)] using hmass
        rw [hn,ENNReal.ofReal_one,one_mul]
  have he (x : Plane) : (∫y,G (x,y))=convolve ρ f x-f x := by
    simp only [G,smul_sub]
    rw [integral_sub (integrable_integrand hp' hf hρ hc x) (hrI.smul_const (f x)),integral_smul_const,hmass,one_smul]
    rfl
  have hm : MemLp (fun x=>convolve ρ f x-f x) (ENNReal.ofReal p) volume :=
    (memLp_convolve hp hf hρ hc).sub hf
  refine ⟨hm,?_⟩
  simp_rw [he] at hraw
  exact ENNReal.toReal_le_of_le_ofReal hε hraw

theorem mollifier_convergence {p : ℝ} (hp : 1≤p) {f : Plane → E}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∀n,MemLp (convolve (MollifierApproximation.mollifier n) f) (ENNReal.ofReal p) volume) ∧
    Tendsto (fun n=>(eLpNorm (fun x=>convolve (MollifierApproximation.mollifier n) f x-f x)
      (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
  have hp' : 1≤ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  refine ⟨fun n=>memLp_convolve hp hf (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := translation_small hp' ENNReal.ofReal_ne_top hf (half_pos hε)
  obtain ⟨N,hN⟩ := MollifierApproximation.supports_shrink hδ
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbound := norm_error_le hp hf (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n) (MollifierApproximation.mollifier_nonneg n)
    (MollifierApproximation.integral_mollifier n) (half_pos hε).le
    (fun y hy=> (hnear y (by
      have hm := hN n hn (subset_tsupport _ (Function.mem_support.mpr hy))
      simpa only [Metric.mem_ball,dist_zero_right] using hm)).le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  exact hbound.2.trans_lt (half_lt_self hε)

end EulerLean.Euler.MollifierStrongLp
