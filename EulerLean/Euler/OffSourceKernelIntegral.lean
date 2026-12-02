import EulerLean.Euler.CanonicalVelocity
import EulerLean.Euler.KernelGradientCancellation
import EulerLean.Foundation.KernelThirdDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Actual off-source differentiation for an arbitrary integrable weight

The source position p may be merely AE measurable and the real weight
merely integrable on an arbitrary measure space. A genuine positive AE
separation from every ACTIVE source label gives one observation ball
with a uniform pole gap before any derivative formula is used. Inactive
labels are constant zero functions, including at a kernel pole.

The original kernel row and the actual operator-gradient row are proved
genuinely integrable from fixed L1 majorants. The primary dominated
parameter-integral theorem then differentiates the ORIGINAL physical K
integral locally. A support-local congruence identifies the explicit
gradient with the actual real fderiv K before returning the physical
operator integral. Bounded real-linear evaluation commutes with that
integral only after genuine operator integrability, giving directional
rows and their actual derivative values.

This applies to core positions a*y and to the original canonical integral
p(y)=y. It requires no smooth source density, L-infinity bound, compact
source, global velocity Lp or desired derivative/membership certificate.
The separation input is geometric and will be derived from the actual
patch carrier. No moving-pole domination is asserted without that gap.
No global principal-value identity or omission of the origin Dirac term
is claimed. The second spatial derivative remains a separate step.
-/

noncomputable section
namespace EulerLean.Euler.OffSourceKernelIntegral
open Set Filter MeasureTheory KernelGradient
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

theorem hasFDerivAt {ω : α → ℝ} (hω : Integrable ω m) {p : α → Plane}
    (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, ω y ≠ 0 → d ≤ ‖x-p y‖) :
    Integrable (fun y => ω y • kernel (x-p y)) m ∧
    Integrable (fun y => ω y • KernelGradient.gradient (x-p y)) m ∧
    HasFDerivAt (fun z : Plane => ∫ y, ω y • kernel (z-p y) ∂m)
      (∫ y, ω y • KernelGradient.gradient (x-p y) ∂m) x := by
  have hhalf : 0 < d/2 := half_pos hd
  have hlow {y : α} (hy : ω y ≠ 0 → d ≤ ‖x-p y‖) {z : Plane}
      (hz : z ∈ Metric.ball x (d/2)) (hn : ω y ≠ 0) : d/2 ≤ ‖z-p y‖ := by
    have hz' : ‖x-z‖ < d/2 := by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    have hh := norm_sub_le_norm_sub_add_norm_sub x z (p y)
    linarith [hy hn]
  have hmeas (z : Plane) : AEStronglyMeasurable (fun y => ω y • kernel (z-p y)) m :=
    hω.aestronglyMeasurable.smul
      ((measurable_kernel.comp_aemeasurable (aemeasurable_const.sub hp)).aestronglyMeasurable)
  have hDmeas (z : Plane) : AEStronglyMeasurable (fun y => ω y • KernelGradient.gradient (z-p y)) m :=
    hω.aestronglyMeasurable.smul
      ((KernelGradientCancellation.measurable_gradient.comp_aemeasurable
        (aemeasurable_const.sub hp)).aestronglyMeasurable)
  have hKI : Integrable (fun y => ω y • kernel (x-p y)) m := by
    apply (hω.norm.mul_const d⁻¹).mono' (hmeas x)
    filter_upwards [hsep] with y hy
    rw [norm_smul,norm_kernel]
    by_cases hn : ω y=0
    · simp only [hn,norm_zero,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (hd.trans_le (hy hn)) hd).mpr (hy hn)) (norm_nonneg _)
  have hBound : ∀ᵐ y ∂m, ∀ z ∈ Metric.ball x (d/2),
      ‖ω y • KernelGradient.gradient (z-p y)‖ ≤ ‖ω y‖*(d/2)⁻¹^2 := by
    filter_upwards [hsep] with y hy
    intro z hz
    rw [norm_smul,KernelGradient.norm_gradient]
    by_cases hn : ω y=0
    · simp only [hn,norm_zero,zero_mul,le_refl]
    · have hh := hlow hy hz hn
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hhalf.trans_le hh) hhalf).mpr hh) 2)
        (norm_nonneg _)
  have hmajor := hω.norm.mul_const ((d/2)⁻¹^2)
  have hDI : Integrable (fun y => ω y • KernelGradient.gradient (x-p y)) m :=
    hmajor.mono' (hDmeas x) (hBound.mono fun y hy => hy x (Metric.mem_ball_self hhalf))
  refine ⟨hKI,hDI,?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => ω y • kernel (z-p y))
    (F' := fun z y => ω y • KernelGradient.gradient (z-p y))
    (bound := fun y => ‖ω y‖*(d/2)⁻¹^2) (Metric.ball_mem_nhds x hhalf)
    (Eventually.of_forall hmeas) hKI (hDmeas x) hBound hmajor
  filter_upwards [hsep] with y hy
  intro z hz
  by_cases hn : ω y=0
  · have hzero : (fun z : Plane => ω y • kernel (z-p y))=fun _ => (0 : Plane) := by
      funext z
      rw [hn]
      exact zero_smul ℝ _
    have hzeroD : ω y • KernelGradient.gradient (z-p y)=0 := by
      rw [hn]
      exact zero_smul ℝ (KernelGradient.gradient (z-p y))
    rw [hzero,hzeroD]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : Plane) z
  · have hzy : z-p y ≠ 0 := norm_pos_iff.mp (hhalf.trans_le (hlow hy hz hn))
    convert! ((KernelGradient.hasFDerivAt_kernel hzy).comp z
      ((hasFDerivAt_id z).sub_const (p y))).const_smul (ω y) using 1

theorem fderiv_eq_integral {ω : α → ℝ} (hω : Integrable ω m) {p : α → Plane}
    (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, ω y ≠ 0 → d ≤ ‖x-p y‖) :
    Integrable (fun y => ω y • fderiv ℝ kernel (x-p y)) m ∧
    fderiv ℝ (fun z : Plane => ∫ y, ω y • kernel (z-p y) ∂m) x =
      ∫ y, ω y • fderiv ℝ kernel (x-p y) ∂m := by
  have hb := hasFDerivAt hω hp hd hsep
  have he : (fun y => ω y • KernelGradient.gradient (x-p y)) =ᵐ[m]
      fun y => ω y • fderiv ℝ kernel (x-p y) := by
    filter_upwards [hsep] with y hy
    by_cases hn : ω y=0
    · rw [hn]
      exact (zero_smul ℝ (KernelGradient.gradient (x-p y))).trans
        (zero_smul ℝ (fderiv ℝ kernel (x-p y))).symm
    · rw [KernelGradient.fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hn)))]
  exact ⟨hb.2.1.congr he,hb.2.2.fderiv.trans (integral_congr_ae he)⟩

theorem directional {ω : α → ℝ} (hω : Integrable ω m) {p : α → Plane}
    (hp : AEMeasurable p m) {x : Plane} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ᵐ y ∂m, ω y ≠ 0 → d ≤ ‖x-p y‖) (v : Plane) :
    Integrable (fun y => ω y • fderiv ℝ kernel (x-p y) v) m ∧
    fderiv ℝ (fun z : Plane => ∫ y, ω y • kernel (z-p y) ∂m) x v =
      ∫ y, ω y • fderiv ℝ kernel (x-p y) v ∂m := by
  have hb := fderiv_eq_integral hω hp hd hsep
  let L : (Plane →L[ℝ] Plane) →L[ℝ] Plane := ContinuousLinearMap.apply ℝ Plane v
  have hi : Integrable (fun y => ω y • fderiv ℝ kernel (x-p y) v) m := by
    simpa only [L,map_smul,ContinuousLinearMap.apply_apply] using L.integrable_comp hb.1
  have he : (∫ y, ω y • fderiv ℝ kernel (x-p y) v ∂m)=
      (∫ y, ω y • fderiv ℝ kernel (x-p y) ∂m) v := by
    simpa only [L,map_smul,ContinuousLinearMap.apply_apply] using L.integral_comp_comm hb.1
  exact ⟨hi,by rw [hb.2,he]⟩

end EulerLean.Euler.OffSourceKernelIntegral
