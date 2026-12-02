import EulerLean.Patch.StoppedHierarchySeparation
import EulerLean.Euler.OffSourceKernelIntegral

/-!
# Actual canonical gradients under stopped hierarchy separation

Source: the absolute-mass gradient estimate in (4.1), PDF pages 30--31.
An integrable nonnegative unit-mass density and a genuine ACTIVE-source gap
supply integrability of BOTH the original kernel row and the operator row.
The actual original canonical convolution is then differentiated by the
proved dominated parameter-integral theorem. Its derivative norm is
bounded using the exact physical kernel norm, with NO 1/(2*pi) factor.

The hierarchy corollary derives the gap from the CURRENT stopped carrier
before applying this calculus. It yields 4/max(R_n,R_k)^2 on the doubled
receiving ball. No smooth source, assigned derivative, global velocity Lp,
space-time smoothness, time derivative or full Lemma 4.2 is assumed or
concluded. Initial transport certificates can later discharge the actual
current integrability, positivity and unit mass used in this spatial leaf.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorGradient
open Set MeasureTheory Euler KernelGradient
open scoped ENNReal

theorem canonical_gradient_bound {μ:Plane→ℝ} (hμ:Integrable μ volume)
    (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hsep:∀ᵐy ∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖):
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • gradient (x-y)) volume ∧
    HasFDerivAt (canonicalVelocity μ) (∫y:Plane,μ y • gradient (x-y)) x ∧
    ‖fderiv ℝ (canonicalVelocity μ) x‖≤d⁻¹^2 := by
  obtain ⟨hKI,hDI,hD⟩:=OffSourceKernelIntegral.hasFDerivAt hμ aemeasurable_id hd hsep
  simp only [id_eq] at hKI hDI hD
  have hmajor:=hμ.mul_const (d⁻¹^2)
  have hb:∀ᵐy ∂(volume:Measure Plane),‖μ y • gradient (x-y)‖≤μ y*(d⁻¹^2):=by
    filter_upwards [hpos,hsep] with y hypos hysep
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hypos,norm_gradient]
    by_cases hy:μ y=0
    · simp only [hy,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ hypos
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (hd.trans_le (hysep hy)) hd).mpr (hysep hy)) 2
  have hnorm: (∫y:Plane,‖μ y • gradient (x-y)‖)≤d⁻¹^2 := by
    calc
      _ ≤ ∫y:Plane,μ y*(d⁻¹^2):=integral_mono_ae hDI.norm hmajor hb
      _ = d⁻¹^2:=by rw [integral_mul_const,hmass,one_mul]
  refine ⟨hKI,hDI,hD,?_⟩
  change ‖fderiv ℝ (fun z:Plane=>∫y:Plane,μ y • kernel (z-y)) x‖≤d⁻¹^2
  rw [hD.fderiv]
  exact (norm_integral_le_integral_norm _).trans hnorm

theorem source_gradient_bound {L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k:ℕ} (hnk:n≠k) (Z x:Plane) {μ:Plane→ℝ}
    (hμ:Integrable μ volume) (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y)
    (hmass:(∫y:Plane,μ y)=1)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hcarrier:∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ y=0):
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>μ y • gradient (x-y)) volume ∧
    HasFDerivAt (canonicalVelocity μ) (∫y:Plane,μ y • gradient (x-y)) x ∧
    ‖fderiv ℝ (canonicalVelocity μ) x‖≤4/(max (Scales.R L n) (Scales.R L k))^2 := by
  have hsep:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnk Z x hx hcarrier
  have hell:0<max (Scales.R L n) (Scales.R L k):=
    (Scales.R_pos L n).trans_le (le_max_left _ _)
  have hh:=canonical_gradient_bound hμ hpos hmass (half_pos hell) hsep
  have he:(max (Scales.R L n) (Scales.R L k)/2)⁻¹^2=
      4/(max (Scales.R L n) (Scales.R L k))^2:=by
    field_simp
    ring
  simpa only [he] using hh

end EulerLean.Patch.HierarchyExteriorGradient
