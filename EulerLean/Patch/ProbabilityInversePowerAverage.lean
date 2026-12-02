import EulerLean.Patch.TwoCenterProbabilityVelocityDifference
import EulerLean.Patch.RadialKernelJetDifference

/-!
# Genuine centroid averaging of conjugate reciprocal powers

Source PDF pp.47--48, second row of (5.12). An arbitrary bounded compact
probability has genuine weighted first/second moments before the actual
centroid cancels the affine term. Primary reciprocal Taylor algebra for
orders zero, one and two bounds the original weighted complex coefficient
integral by 88*variance/ell^(n+3). No radial/Wiener profile is assumed.

True closed-carrier separation yields active pole clearance before local
continuity and weighted integrability. All original coefficient, constant
and linear rows are integrable BEFORE subtracting their integrals. These
complex coefficients can later be sent through existing bounded REAL
linear maps to the actual physical DK and D2K operator rows. That later
application must still identify genuine canonical derivatives and may not
infer a Hessian merely from a pointwise gradient identity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ProbabilityInversePowerAverage
open Set Filter MeasureTheory Euler CorrectedEnergyStatic RadialKernelJetDifference
open scoped Topology ENNReal

theorem bound {μ : Plane→ℝ} (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass : (∫y:Plane,μ y)=1)
    {r ell : ℝ} (hr : 0<r) (hell : 0<ell) (hfar : 4*r≤ell)
    (hcarrier : ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center μ) r→μ y=0)
    (x : Plane) (hx : ell≤‖x-center μ‖) (n : ℕ) (hn : n≤2) :
    Integrable μ volume ∧ Integrable (fun y:Plane=>μ y • y) volume ∧
    Integrable (fun y:Plane=>μ y*‖y-center μ‖^2) volume ∧
    (∀ᵐy∂(volume:Measure Plane),μ y≠0→ell/2≤‖x-y‖) ∧
    Integrable (fun y:Plane=>μ y • inversePower n (x-y)) volume ∧
    ‖(∫y:Plane,μ y • inversePower n (x-y))-inversePower n (x-center μ)‖≤
      (88/ell^(n+3))*variance μ := by
  let b:=center μ
  let F:=fun y:Plane=>inversePower n (x-y)
  let L:=KernelGradient.antiLinear ((n+1:ℂ)/(star (x-b))^(n+2))
  have hMom:=PairVariance.integrable_centered_moments hTop hcarrier b
  have hFirst : Integrable (fun y:Plane=>μ y • y) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier continuousOn_id
  have hRad : r≤ell/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    calc
      r*2≤r*4 := mul_le_mul_of_nonneg_left (by norm_num) hr.le
      _≤ell := by simpa only [mul_comm] using hfar)
  have hHalf (y:Plane) (hy:y∈Metric.closedBall b r) : ‖star (y-b)‖≤‖x-b‖/2 := by
    rw [norm_star]
    have hyN : ‖y-b‖≤r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    exact hyN.trans (hRad.trans (div_le_div_of_nonneg_right hx (by norm_num)))
  have hNoPole (y:Plane) (hy:y∈Metric.closedBall b r) : x-y≠0 := by
    have hh:=KernelReciprocalTaylor.half_distance_lower
      (hell.trans_le hx) (norm_star (x-b)) (hHalf y hy)
    apply star_ne_zero.mp
    have he : star (x-y)=star (x-b)-star (y-b) := by
      rw [←star_sub,sub_sub_sub_cancel_right]
    exact he.symm ▸ hh.2.1
  have hGap : ∀ᵐy∂(volume:Measure Plane),μ y≠0→ell/2≤‖x-y‖ := by
    filter_upwards [hcarrier] with y hy hnμ
    have hyB : y∈Metric.closedBall b r := by
      by_contra hout
      exact hnμ (hy hout)
    have hh:=KernelReciprocalTaylor.half_distance_lower
      (hell.trans_le hx) (norm_star (x-b)) (hHalf y hyB)
    have he : star (x-b)-star (y-b)=star (x-y) := by
      rw [←star_sub,sub_sub_sub_cancel_right]
    rw [he,norm_star] at hh
    exact (div_le_div_of_nonneg_right hx (by norm_num)).trans hh.2.2
  have hFC : ContinuousOn F (Metric.closedBall b r) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div
      ((Complex.continuous_conj.continuousAt.comp (continuousAt_const.sub continuousAt_id)).pow (n+1))
      (pow_ne_zero _ (star_ne_zero.mpr (hNoPole y hy)))
  have hRow:=CenteredDensityEstimate.integrable_weighted hTop hcarrier hFC
  have hLin : Integrable (fun y:Plane=>μ y • L (y-b)) volume := by
    simpa only [map_smul] using L.integrable_comp hMom.2.1
  have hLinZero : (∫y:Plane,μ y • L (y-b))=0 := by
    calc
      _=L (∫y:Plane,μ y • (y-b)) := by
        simpa only [map_smul] using L.integral_comp_comm hMom.2.1
      _=0 := by
        rw [show (∫y:Plane,μ y • (y-b))=0 from
          CenteredDensityEstimate.first_moment_centroid hTop hcarrier hmass,map_zero]
  have hConst : Integrable (fun y:Plane=>μ y • F b) volume := hMom.1.smul_const _
  have hEq : (∫y:Plane,μ y • (F y-F b-L (y-b)))=(∫y:Plane,μ y • F y)-F b := by
    have hS1:=integral_sub hRow hConst
    have hS2:=integral_sub (hRow.sub hConst) hLin
    simp only [Pi.sub_apply] at hS1 hS2
    simp_rw [smul_sub]
    rw [hS2,hS1,integral_smul_const,hmass,one_smul,hLinZero,sub_zero]
  have hPoint (y:Plane) (hy:y∈Metric.closedBall b r) :
      ‖F y-F b-L (y-b)‖≤(88/ell^(n+3))*‖y-b‖^2 := by
    have hTaylor:=KernelReciprocalTaylor.norm_inv_pow_remainder_le n hn
      (hell.trans_le hx) (norm_star (x-b)) (hHalf y hy)
    have he : F y-F b-L (y-b)=
        1/(star (x-b)-star (y-b))^(n+1)-1/(star (x-b))^(n+1)-
          (n+1:ℂ)*star (y-b)/(star (x-b))^(n+2) := by
      dsimp only [F,L,inversePower]
      rw [show star (x-y)=star (x-b)-star (y-b) by rw [←star_sub,sub_sub_sub_cancel_right]]
      simp only [KernelGradient.antiLinear_apply]
      ring
    rw [he]
    calc
      _≤88*‖star (y-b)‖^2/‖x-b‖^(n+3) := hTaylor
      _≤88*‖y-b‖^2/ell^(n+3) := by
        rw [norm_star]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hell _) (pow_le_pow_left₀ hell.le hx _)
      _=_ := by ring
  refine ⟨hMom.1,hFirst,hMom.2.2,hGap,hRow,?_⟩
  change ‖(∫y:Plane,μ y • F y)-F b‖≤(88/ell^(n+3))*∫y:Plane,μ y*‖y-b‖^2
  rw [←hEq,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hMom.2.2.const_mul (88/ell^(n+3)))
  filter_upwards [hpos,hcarrier] with y hy hs
  by_cases hin : y∈Metric.closedBall b r
  · rw [norm_smul,Real.norm_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_left (hPoint y hin) hy).trans_eq (by ring)
  · simp only [hs hin,zero_smul,norm_zero,zero_mul,mul_zero,le_refl]

end EulerLean.Patch.ProbabilityInversePowerAverage
