import EulerLean.Patch.ExteriorRealCauchyBounds
import EulerLean.Patch.SeparatedCanonicalSpeed
import EulerLean.Euler.OffSourceKernelDivCurl

/-!
# Absolute spatial Cauchy bounds for an original probability field

Source: PDF page 32, the absolute source-field derivative ingredient of
(4.5). An actual active-source gap supplies genuine original kernel/DK
row integrability on a whole receiving ball. Differentiability and exact
off-source div/curl cancellation are proved before the actual probability
field is shown antiholomorphic and the real Cauchy estimate is applied.
No density height, incoming analyticity, derivative bound, source smoothness
or material derivative is assumed. Every real spatial order is covered,
including zero. This is a spatial ingredient, not full (4.5) or time regularity.
-/

noncomputable section
namespace EulerLean.Patch.SeparatedCanonicalAllDerivatives
open Set Filter MeasureTheory Euler
open Euler.PlanarDivCurl Euler.PlanarConvection

theorem all_orders {μ : Plane → ℝ} (hμ : Integrable μ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) (hmass : (∫ y : Plane, μ y) = 1)
    {x : Plane} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → d ≤ ‖x-y‖) (n : ℕ) :
    Integrable (fun y : Plane => μ y • kernel (x-y)) volume ∧
      Integrable (fun y : Plane => μ y • fderiv ℝ kernel (x-y)) volume ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (canonicalVelocity μ) x ∧
      ‖iteratedFDeriv ℝ n (canonicalVelocity μ) x‖ ≤ (n.factorial : ℝ) * (2/d) / (d/4)^n := by
  let S : Set Plane := Metric.ball x (d/2)
  have hNear (z : Plane) (hz : z ∈ S) :
      ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → d/2 ≤ ‖z-y‖ := by
    have hzx : ‖x-z‖ < d/2 := by
      simpa only [S,Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    filter_upwards [hgap] with y hy hn
    have ht := norm_sub_le_norm_sub_add_norm_sub x z y
    linarith only [hy hn,hzx,ht]
  have hRows (z : Plane) (hz : z ∈ S) :
      Integrable (fun y : Plane => μ y • kernel (z-y)) volume ∧
      Integrable (fun y : Plane => μ y • fderiv ℝ kernel (z-y)) volume :=
    ⟨(OffSourceKernelIntegral.hasFDerivAt hμ aemeasurable_id (half_pos hd) (hNear z hz)).1,
      (OffSourceKernelIntegral.fderiv_eq_integral hμ aemeasurable_id (half_pos hd) (hNear z hz)).1⟩
  have hProp (z : Plane) (hz : z ∈ S) :=
    OffSourceKernelDivCurl.hasFDerivAt_div_curl hμ aemeasurable_id (half_pos hd) (hNear z hz)
  have hDiff : DifferentiableOn ℝ (canonicalVelocity μ) S :=
    fun z hz => (hProp z hz).2.1.differentiableAt.differentiableWithinAt
  have hDiv : ∀ z ∈ S, divergenceMap (fderiv ℝ (canonicalVelocity μ) z) = 0 :=
    fun z hz => (hProp z hz).2.2.1
  have hCurl : ∀ z ∈ S, curlMap (fderiv ℝ (canonicalVelocity μ) z) = 0 :=
    fun z hz => (hProp z hz).2.2.2
  have hBall : Metric.closedBall x (d/4) ⊆ S := by
    intro z hz
    have hh := Metric.mem_closedBall.mp hz
    change dist z x < d/2
    linarith only [hh,hd]
  have hCircle (z : Plane) (hz : z ∈ Metric.sphere x (d/4)) : ‖canonicalVelocity μ z‖ ≤ 2/d := by
    have hh := SeparatedCanonicalSpeed.bound hμ hpos hmass (half_pos hd)
      (hNear z (hBall (Metric.sphere_subset_closedBall hz)))
    simpa only [inv_div] using hh.2
  have hC := ExteriorRealCauchyBounds.norm_iteratedFDeriv_le Metric.isOpen_ball hDiff hDiv hCurl
    (by positivity : 0 < d/4) hBall hCircle n
  have hx : x ∈ S := Metric.mem_ball_self (half_pos hd)
  exact ⟨(hRows x hx).1,(hRows x hx).2,hC⟩

end EulerLean.Patch.SeparatedCanonicalAllDerivatives
