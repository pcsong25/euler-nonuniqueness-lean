import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Euler.OffSourceKernelIntegral
import EulerLean.Foundation.KernelEstimates

/-!
# Two actual probability sources: displacement plus separate variances

Source PDF p.47, the second row of (5.12), order zero. Each density is
merely a genuine bounded compact probability; no radial or Wiener chart
is supplied. Centers are the original raw probability centroids and the
closed carriers lie about those actual centers. Weighted first/second
integrability and original signed K/DK rows with true canonical derivatives
are derived before comparison. Convex Taylor averaging uses the genuine
mass and first-moment cancellation, separately for the two sources.

Only endpoint source-observer separation is used for the point-kernel
comparison. The exact relative displacement is retained, as are BOTH
actual variances and arbitrary signed circulation. No segment crossing
assumption, covariance/chart difference, desired point-vortex error,
relative hierarchy envelope, phase, time or PDE law is an input.

This is the order-zero probability counterpart of the chart comparison.
Orders one and two require a separate genuine operator-valued averaging
producer; they are not inferred from this velocity estimate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TwoCenterProbabilityVelocityDifference
open Set Filter MeasureTheory Euler CorrectedEnergyStatic CentroidAveragingError
open scoped Topology ENNReal

private theorem centroid_error {μ : Plane→ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass : (∫y:Plane,μ y)=1)
    {r ell : ℝ} (hr : 0<r) (hell : 0<ell) (hfar : 4*r≤ell)
    (hcarrier : ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    {x : Plane} (hx : ell≤‖x-center μ‖) :
    Integrable μ volume ∧ Integrable (fun y:Plane=>μ y • y) volume ∧
    Integrable (fun y:Plane=>μ y*‖y-center μ‖^2) volume ∧
    (∀ᵐy∂(volume:Measure Plane),μ y≠0→ell/2≤‖x-y‖) ∧
    ‖canonicalVelocity μ x-kernel (x-center μ)‖≤(16/ell^3)*variance μ := by
  have hMom:=PairVariance.integrable_centered_moments hTop hcarrier (center μ)
  have hFirst : Integrable (fun y:Plane=>μ y • y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier continuousOn_id
  have hGap : ∀ᵐy∂(volume:Measure Plane),μ y≠0→ell/2≤‖x-y‖ := by
    filter_upwards [hcarrier] with y hy hn
    have hyB : y∈Metric.closedBall (center μ) r := by
      by_contra hout
      exact hn (hy hout)
    have hyN:=Metric.mem_closedBall.mp hyB
    rw [dist_eq_norm] at hyN
    have hTri:=norm_sub_le_norm_sub_add_norm_sub x y (center μ)
    have hRad : r≤ell/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      calc
        r*2≤r*4 := mul_le_mul_of_nonneg_left (by norm_num) hr.le
        _≤ell := by simpa only [mul_comm] using hfar)
    have hLow : ell≤‖x-y‖+r := hx.trans (hTri.trans (add_le_add le_rfl hyN))
    calc
      ell/2=ell-ell/2 := by ring
      _≤ell-r := sub_le_sub_left hRad ell
      _≤‖x-y‖ := (sub_le_iff_le_add).mpr hLow
  have hK:=kernel_hessian_bound hell (show r≤ell/4 from
      (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by simpa only [mul_comm] using hfar))
    (show ell≤‖center μ-x‖ by simpa only [norm_sub_rev] using hx)
  have hInside (y:Plane) (hy:y∈Metric.closedBall (center μ) r) : ‖y-center μ‖<2*r := by
    have hh:=Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at hh
    exact hh.trans_lt (by linarith only [hr])
  have hAverage:=NeutralClusterVelocityTaylor.average_remainder_bound
    (convex_closedBall (center μ) r) (fun y hy=>(hK y (hInside y hy)).1)
    (fun y hy=>(hK y (hInside y hy)).2) hTop hpos hmass hcarrier
    (Subset.refl _) (Metric.mem_closedBall_self hr.le)
  have hBound : ‖(∫y:Plane,μ y • kernel (y-x))-kernel (center μ-x)‖≤(16/ell^3)*variance μ := by
    simpa only [sub_self,map_zero,sub_zero,norm_zero,zero_pow (by decide : 2≠0),add_zero] using hAverage.2.2.2.2
  have hReverse (y:Plane) : kernel (x-y)=-kernel (y-x) := by
    rw [show x-y=-(y-x) by simp only [neg_sub],kernel_neg]
  have hEq : canonicalVelocity μ x-kernel (x-center μ)=
      -((∫y:Plane,μ y • kernel (y-x))-kernel (center μ-x)) := by
    change (∫y:Plane,μ y • kernel (x-y))-kernel (x-center μ)=_
    simp_rw [hReverse,smul_neg,integral_neg]
    rw [neg_sub_neg,neg_sub]
  exact ⟨hMom.1,hFirst,hMom.2.2,hGap,by rw [hEq,norm_neg];exact hBound⟩

theorem bounds {μ ν : Plane→ℝ}
    (hμTop : MemLp μ ⊤ volume) (hνTop : MemLp ν ⊤ volume)
    (hμpos : ∀ᵐy∂(volume:Measure Plane),0≤μ y) (hνpos : ∀ᵐy∂(volume:Measure Plane),0≤ν y)
    (hμmass : (∫y:Plane,μ y)=1) (hνmass : (∫y:Plane,ν y)=1)
    {r ell : ℝ} (hr : 0<r) (hell : 0<ell) (hfar : 4*r≤ell)
    (hμcarrier : ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    (hνcarrier : ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center ν) r→ν y=0)
    (Γ : ℝ) (x₁ x₂ : Plane) (hx₁ : ell≤‖x₁-center μ‖) (hx₂ : ell≤‖x₂-center ν‖) :
    Integrable μ volume ∧ Integrable ν volume ∧
    Integrable (fun y:Plane=>μ y • y) volume ∧ Integrable (fun y:Plane=>ν y • y) volume ∧
    Integrable (fun y:Plane=>μ y*‖y-center μ‖^2) volume ∧
    Integrable (fun y:Plane=>ν y*‖y-center ν‖^2) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ y) • KernelGradient.gradient (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • KernelGradient.gradient (x₂-y)) volume ∧
    HasFDerivAt (canonicalVelocity (fun y=>Γ*μ y))
      (∫y:Plane,(Γ*μ y) • KernelGradient.gradient (x₁-y)) x₁ ∧
    HasFDerivAt (canonicalVelocity (fun y=>Γ*ν y))
      (∫y:Plane,(Γ*ν y) • KernelGradient.gradient (x₂-y)) x₂ ∧
    ‖canonicalVelocity (fun y=>Γ*μ y) x₁-canonicalVelocity (fun y=>Γ*ν y) x₂‖≤
      |Γ| *((1/ell^2)*‖(x₁-center μ)-(x₂-center ν)‖+(16/ell^3)*(variance μ+variance ν)) := by
  have hμ:=centroid_error hμTop hμpos hμmass hr hell hfar hμcarrier hx₁
  have hν:=centroid_error hνTop hνpos hνmass hr hell hfar hνcarrier hx₂
  have hDμ:=OffSourceKernelIntegral.hasFDerivAt (hμ.1.const_mul Γ) aemeasurable_id (half_pos hell)
    (hμ.2.2.2.1.mono fun y hy hn=>hy (fun hz=>hn (by rw [hz,mul_zero])))
  have hDν:=OffSourceKernelIntegral.hasFDerivAt (hν.1.const_mul Γ) aemeasurable_id (half_pos hell)
    (hν.2.2.2.1.mono fun y hy hn=>hy (fun hz=>hn (by rw [hz,mul_zero])))
  have hPoint : ‖kernel (x₁-center μ)-kernel (x₂-center ν)‖≤
      (1/ell^2)*‖(x₁-center μ)-(x₂-center ν)‖ := by
    exact (norm_kernel_sub_le hell hx₁ hx₂).trans_eq (by ring)
  have hUnsigned : ‖canonicalVelocity μ x₁-canonicalVelocity ν x₂‖≤
      (1/ell^2)*‖(x₁-center μ)-(x₂-center ν)‖+(16/ell^3)*(variance μ+variance ν) := by
    calc
      _=‖(canonicalVelocity μ x₁-kernel (x₁-center μ))+
          (kernel (x₁-center μ)-kernel (x₂-center ν))+
          (kernel (x₂-center ν)-canonicalVelocity ν x₂)‖ := by
        congr 1
        simp only [sub_add_sub_cancel]
      _≤‖canonicalVelocity μ x₁-kernel (x₁-center μ)‖+
          ‖kernel (x₁-center μ)-kernel (x₂-center ν)‖+
          ‖kernel (x₂-center ν)-canonicalVelocity ν x₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _≤(16/ell^3)*variance μ+(1/ell^2)*‖(x₁-center μ)-(x₂-center ν)‖+(16/ell^3)*variance ν := by
        rw [norm_sub_rev (kernel (x₂-center ν))]
        exact add_le_add (add_le_add hμ.2.2.2.2 hPoint) hν.2.2.2.2
      _=_ := by ring
  refine ⟨hμ.1,hν.1,hμ.2.1,hν.2.1,hμ.2.2.1,hν.2.2.1,hDμ.1,hDν.1,
    hDμ.2.1,hDν.2.1,hDμ.2.2,hDν.2.2,?_⟩
  have hScale (σ:Plane→ℝ) (x:Plane) : canonicalVelocity (fun y=>Γ*σ y) x=Γ • canonicalVelocity σ x := by
    simp only [canonicalVelocity,mul_smul,integral_smul]
  rw [hScale,hScale,←smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hUnsigned (abs_nonneg Γ)

end EulerLean.Patch.TwoCenterProbabilityVelocityDifference
