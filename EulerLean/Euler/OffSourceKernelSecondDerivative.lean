import EulerLean.Euler.OffSourceKernelIntegral
import EulerLean.Foundation.KernelSecondOperator

/-!
# Genuine second off-source derivative of the original physical velocity

An arbitrary integrable real source weight and a genuinely AE measurable
source map suffice. A positive AE gap at every ACTIVE source supplies one
observation ball with a uniform pole clearance before differentiating.
Inactive zero weights are constant zero functions, even at a kernel pole.

The reciprocal-square coefficient and its actual operator derivative have
fixed L1 majorants. Primary dominated parameter integration differentiates
the true coefficient integral. The proved antiLinearMap continuous linear
map commutes with that genuinely integrable coefficient row and its chain
rule gives the FULL Frechet derivative of the original velocity's fderiv.
The actual first derivative agrees with this coefficient representation on
one neighborhood, not merely at the observation point.

Finally bounded linear evaluation commutes with the genuinely integrable
operator row. Only afterward is its support-local formula identified with
the actual iterated directional derivative secondKernel. Thus both the
original weighted secondKernel row's integrability and its equality to the
actual Hessian of the ORIGINAL K integral are proved, without a smooth or
bounded source hypothesis, an assumed second derivative, or a global u Lp
hypothesis. This is local off-source calculus, not a global PV-gradient
formula, a derivative statement at the origin, or a claim that the physical
origin Dirac contribution vanishes.
-/

noncomputable section
namespace EulerLean.Euler.OffSourceKernelSecondDerivative
open Set Filter MeasureTheory KernelGradient KernelSecondOperator
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

theorem hasFDerivAt_coefficientIntegral {ω : α → ℝ} (hω : Integrable ω m)
    {p : α → Plane} (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, ω y ≠ 0 → d ≤ ‖x-p y‖) :
    Integrable (fun y => ω y • (-Complex.I/(star (x-p y))^2)) m ∧
    Integrable (fun y => ω y • antiLinear (2*Complex.I/(star (x-p y))^3)) m ∧
    HasFDerivAt (fun z : Plane => ∫ y, ω y • (-Complex.I/(star (z-p y))^2) ∂m)
      (∫ y, ω y • antiLinear (2*Complex.I/(star (x-p y))^3) ∂m) x := by
  have hhalf : 0 < d/2 := half_pos hd
  have hlow {y : α} (hy : ω y ≠ 0 → d ≤ ‖x-p y‖) {z : Plane}
      (hz : z ∈ Metric.ball x (d/2)) (hn : ω y ≠ 0) : d/2 ≤ ‖z-p y‖ := by
    have hz' : ‖x-z‖ < d/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    linarith [norm_sub_le_norm_sub_add_norm_sub x z (p y),hy hn]
  have hmeas (z : Plane) : AEStronglyMeasurable
      (fun y => ω y • (-Complex.I/(star (z-p y))^2)) m :=
    hω.aestronglyMeasurable.smul
      ((aemeasurable_const.div ((Complex.continuous_conj.measurable.comp_aemeasurable
        (aemeasurable_const.sub hp)).pow_const 2)).aestronglyMeasurable)
  have hDmeas (z : Plane) : AEStronglyMeasurable
      (fun y => ω y • antiLinear (2*Complex.I/(star (z-p y))^3)) m :=
    hω.aestronglyMeasurable.smul
      ((KernelGradientCancellation.continuous_antiLinear.measurable.comp_aemeasurable
        (aemeasurable_const.div ((Complex.continuous_conj.measurable.comp_aemeasurable
          (aemeasurable_const.sub hp)).pow_const 3))).aestronglyMeasurable)
  have hCI : Integrable (fun y => ω y • (-Complex.I/(star (x-p y))^2)) m := by
    apply (hω.norm.mul_const (1/d^2)).mono' (hmeas x)
    filter_upwards [hsep] with y hy
    rw [norm_smul]
    by_cases hn : ω y=0
    · simp only [hn,norm_zero,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [norm_div,norm_neg,Complex.norm_I,norm_pow,norm_star]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ hd.le (hy hn) 2)
  have hBound : ∀ᵐ y ∂m, ∀ z ∈ Metric.ball x (d/2),
      ‖ω y • antiLinear (2*Complex.I/(star (z-p y))^3)‖ ≤ ‖ω y‖*(2/(d/2)^3) := by
    filter_upwards [hsep] with y hy
    intro z hz
    rw [norm_smul,norm_antiLinear]
    by_cases hn : ω y=0
    · simp only [hn,norm_zero,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [norm_div,norm_mul,Complex.norm_two,Complex.norm_I,norm_pow,norm_star,mul_one]
      exact div_le_div_of_nonneg_left (show (0:ℝ)≤2 by norm_num) (by positivity)
        (pow_le_pow_left₀ hhalf.le (hlow hy hz hn) 3)
  have hmajor := hω.norm.mul_const (2/(d/2)^3)
  have hDI : Integrable
      (fun y => ω y • antiLinear (2*Complex.I/(star (x-p y))^3)) m :=
    hmajor.mono' (hDmeas x) (hBound.mono fun y hy => hy x (Metric.mem_ball_self hhalf))
  refine ⟨hCI,hDI,?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => ω y • (-Complex.I/(star (z-p y))^2))
    (F' := fun z y => ω y • antiLinear (2*Complex.I/(star (z-p y))^3))
    (bound := fun y => ‖ω y‖*(2/(d/2)^3)) (Metric.ball_mem_nhds x hhalf)
    (Eventually.of_forall hmeas) hCI (hDmeas x) hBound hmajor
  filter_upwards [hsep] with y hy
  intro z hz
  by_cases hn : ω y=0
  · have hzero : (fun z : Plane => ω y • (-Complex.I/(star (z-p y))^2))=
        fun _ => (0 : Plane) := by funext z; simp only [hn,zero_smul]
    have hzeroD : ω y • antiLinear (2*Complex.I/(star (z-p y))^3)=0 := by
      rw [hn]
      exact zero_smul ℝ (antiLinear (2*Complex.I/(star (z-p y))^3))
    rw [hzero,hzeroD]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : Plane) z
  · have hzy : z-p y ≠ 0 := norm_pos_iff.mp (hhalf.trans_le (hlow hy hz hn))
    have hc : HasFDerivAt (fun q : Plane => -Complex.I/(star q)^2)
        (antiLinear (2*Complex.I/(star (z-p y))^3)) (z-p y) := by
      have hh := hasFDerivAt_conj_comp
        (hasDerivAt_const_div_sq (-Complex.I) (star_ne_zero.mpr hzy))
      convert! hh using 1
      congr 1
      ring
    convert! (hc.comp z ((hasFDerivAt_id z).sub_const (p y))).const_smul (ω y) using 1

theorem hasFDerivAt_fderiv {ω : α → ℝ} (hω : Integrable ω m)
    {p : α → Plane} (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, ω y ≠ 0 → d ≤ ‖x-p y‖) :
    Integrable (fun y => ω y • antiLinear (2*Complex.I/(star (x-p y))^3)) m ∧
    HasFDerivAt (fderiv ℝ (fun z : Plane => ∫ y, ω y • kernel (z-p y) ∂m))
      (antiLinearMap.comp (∫ y, ω y • antiLinear (2*Complex.I/(star (x-p y))^3) ∂m)) x := by
  have hh := hasFDerivAt_coefficientIntegral hω hp hd hsep
  refine ⟨hh.2.1,(antiLinearMap.hasFDerivAt.comp x hh.2.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with z hz
  have hsepz : ∀ᵐ y ∂m, ω y ≠ 0 → d/2 ≤ ‖z-p y‖ := by
    filter_upwards [hsep] with y hy
    intro hn
    have hz' : ‖x-z‖ < d/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    linarith [norm_sub_le_norm_sub_add_norm_sub x z (p y),hy hn]
  have hc := hasFDerivAt_coefficientIntegral hω hp (half_pos hd) hsepz
  have he : (∫ y, ω y • gradient (z-p y) ∂m)=
      antiLinearMap (∫ y, ω y • (-Complex.I/(star (z-p y))^2) ∂m) := by
    simpa only [map_smul,antiLinearMap_apply,gradient] using
      antiLinearMap.integral_comp_comm hc.1
  exact (OffSourceKernelIntegral.hasFDerivAt hω hp (half_pos hd) hsepz).2.2.fderiv.trans he

theorem second_directional {ω : α → ℝ} (hω : Integrable ω m)
    {p : α → Plane} (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, ω y ≠ 0 → d ≤ ‖x-p y‖) (v w : Plane) :
    Integrable (fun y => ω y • secondKernel (x-p y) v w) m ∧
    fderiv ℝ (fderiv ℝ (fun z : Plane => ∫ y, ω y • kernel (z-p y) ∂m)) x v w =
      ∫ y, ω y • secondKernel (x-p y) v w ∂m := by
  have hh := hasFDerivAt_fderiv hω hp hd hsep
  let L : (Plane →L[ℝ] Plane) →L[ℝ] Plane :=
    ((ContinuousLinearMap.apply ℝ Plane w).comp antiLinearMap).comp
      (ContinuousLinearMap.apply ℝ Plane v)
  have heval (q : Plane) :
      L (antiLinear (2*Complex.I/(star q)^3))=secondOperator q v w := rfl
  have hproxy : Integrable (fun y => ω y • secondOperator (x-p y) v w) m := by
    simpa only [map_smul,heval] using L.integrable_comp hh.1
  have he : (fun y => ω y • secondOperator (x-p y) v w)=ᵐ[m]
      fun y => ω y • secondKernel (x-p y) v w := by
    filter_upwards [hsep] with y hy
    by_cases hn : ω y=0
    · rw [hn]
      exact (zero_smul ℝ _).trans (zero_smul ℝ _).symm
    · rw [secondOperator_apply_eq_secondKernel (norm_pos_iff.mp (hd.trans_le (hy hn)))]
  have hi : (∫ y, ω y • secondOperator (x-p y) v w ∂m)=
      L (∫ y, ω y • antiLinear (2*Complex.I/(star (x-p y))^3) ∂m) := by
    simpa only [map_smul,heval] using L.integral_comp_comm hh.1
  refine ⟨hproxy.congr he,?_⟩
  rw [hh.2.fderiv,← integral_congr_ae he,hi]
  rfl

end EulerLean.Euler.OffSourceKernelSecondDerivative
