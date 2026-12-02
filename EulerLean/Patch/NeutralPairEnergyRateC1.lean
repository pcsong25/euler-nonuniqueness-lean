import EulerLean.Patch.NeutralPairEnergyTransport
import EulerLean.Patch.ClusterSourceEnergyRateC1
import EulerLean.Patch.CenteredStreamRateC1

/-!
# Genuine C1 radial pair-energy cancellation at one query

Source PDF25,80--81. The actual two fixed-base radial J_i are derived
from genuine field/Jacobian C1, spatial infinity and divergence zero.
The SAME shared singular error cancels the common -K(d) BEFORE its
work is bounded; only the true exterior difference multiplies it.
The rate bound costs A+B and retains the source cross-center quotient.
No prescribed-potential time jet, assigned energy derivative, energy
law, variance cap, W cost or concentration estimate is an input.
This is a selected-time calculus leaf, not a temporal energy law.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairEnergyRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open NeutralPairCentroidDynamics NeutralPairEnergyTransport
open scoped ENNReal Topology

def radialSourceRate (μ:Fin 2→ℝ→Plane→ℝ) (u:ℝ→Plane→Plane) (t:ℝ):ℝ:=
  -(∑i,strengths i*CenteredStreamRate.centeredRate (μ i t)
      (ParametricStreamFunction.stream (Function.uncurry (exterior μ u)) (centroid (μ i) t))
      (Function.uncurry (exterior μ u)) t (pointVelocity μ u t i))-
    inner ℝ (perp (exterior μ u t (centroid (μ 0) t)-exterior μ u t (centroid (μ 1) t)))
      (sharedError μ t)

theorem cluster_rate_eq {μ:Fin 2→ℝ→Plane→ℝ} {u:ℝ→Plane→Plane}
    {P:ℝ×Plane→ℝ} {t:ℝ}
    (h1:∀i,MemLp (μ i t) 1 volume) (hTop:∀i,MemLp (μ i t) ⊤ volume)
    (hstream:∀i,perp (gradient (fun y:Plane=>P (t,y)) (centers μ i t))=
      exterior μ u t (centers μ i t)) :
    ClusterSourceEnergyRateC1.radialSourceRate strengths μ u P t=radialSourceRate μ u t:=by
  unfold ClusterSourceEnergyRateC1.radialSourceRate radialSourceRate
  rw [internal_work_eq h1 hTop hstream]
  simp_rw [pointVelocity_eq hstream]
  rfl

theorem rate_bound_at {μ:Fin 2→ℝ→Plane→ℝ} {u:ℝ→Plane→Plane}
    {t r ell A B:ℝ} (hr:0<r) (hell:0<ell)
    (hsep:ell≤‖separation μ t‖) (hrd:r≤‖separation μ t‖/8) (hA:0≤A) (hB:0≤B)
    (h1:∀i,MemLp (μ i t) 1 volume) (hTop:∀i,MemLp (μ i t) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ i t x)
    (hmass:∀i,(∫x:Plane,μ i t x)=1)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    (I:Fin 2→Set ℝ) (hI:∀i,IsOpen (I i)) (htI:∀i,t∈I i)
    (hV:∀i,ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
      (I i×ˢMetric.ball (centroid (μ i) t) (2*r)))
    (hG:∀i,ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)))
      (I i×ˢMetric.ball (centroid (μ i) t) (2*r)))
    (hSlice:∀i,∀s∈I i,ContDiffOn ℝ (⊤:ℕ∞) (exterior μ u s)
      (Metric.ball (centroid (μ i) t) (2*r)))
    (hdiv:∀i,∀s∈I i,∀x∈Metric.ball (centroid (μ i) t) (2*r),
      LinearMap.trace ℝ Plane
        (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)) (s,x)).toLinearMap=0)
    (hmaterial:∀i j x,‖x-centroid (μ j) t‖<2*r→
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t,x)‖≤B)
    (hcross:‖exterior μ u t (centroid (μ 0) t)-exterior μ u t (centroid (μ 1) t)‖≤
      A*‖separation μ t‖) :
    (∀i,Integrable (fun x:Plane=>μ i t x*CenteredStreamRate.remainder
      (AdaptedTimeDerivative.materialScalar
        (ParametricStreamFunction.stream (Function.uncurry (exterior μ u)) (centroid (μ i) t))
        t (pointVelocity μ u t i)) (centroid (μ i) t) x) volume) ∧
    |radialSourceRate μ u t|≤(1+128/ell^2)*(A+B)*
      (CorrectedEnergyStatic.variance (μ 0 t)+CorrectedEnergyStatic.variance (μ 1 t)):=by
  have hj (i:Fin 2):=CenteredStreamRateC1.local_stream_rate_bound (hI i) hr
    (hTop i) (hpos i) (hmass i) (hs i) (hV i) (hG i) (hSlice i) (hdiv i) (htI i)
    (pointVelocity μ u t i) (hmaterial i i)
  have hJ (i : Fin 2) : 0 ≤ CorrectedEnergyStatic.variance (μ i t) :=
    integral_nonneg_of_ae ((hpos i).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  let J := CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)
  have hJ0 : 0 ≤ J := add_nonneg (hJ 0) (hJ 1)
  have hd : 0 < ‖separation μ t‖ := hell.trans_le hsep
  have he := CentroidAveragingError.pairAverage_centroid_error (h1 0) (hTop 0) (h1 1) (hTop 1)
    (hpos 0) (hpos 1) (hmass 0) (hmass 1) hr hd hrd (hs 0) (hs 1)
    (le_refl ‖separation μ t‖)
  have hshared : ‖sharedError μ t‖ ≤ (128 / ‖separation μ t‖ ^ 3) * J := by
    rw [show sharedError μ t = -(CentroidAveragingError.pairAverage (μ 0 t) (μ 1 t) -
      kernel (separation μ t)) by unfold sharedError; rw [neg_sub,sub_eq_add_neg,add_comm], norm_neg]
    exact he
  have hc : |inner ℝ (perp (exterior μ u t (centroid (μ 0) t) -
      exterior μ u t (centroid (μ 1) t))) (sharedError μ t)| ≤ (128 * A / ell ^ 2) * J := by
    calc
      _ ≤ ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ *
          ‖sharedError μ t‖ := by
        have hh := norm_inner_le_norm (𝕜 := ℝ)
          (perp (exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t))) (sharedError μ t)
        simpa only [Real.norm_eq_abs, norm_perp] using hh
      _ ≤ (A * ‖separation μ t‖) * ((128 / ‖separation μ t‖ ^ 3) * J) :=
        mul_le_mul hcross hshared (norm_nonneg _) (mul_nonneg hA hd.le)
      _ = (128 * A / ‖separation μ t‖ ^ 2) * J := by field_simp
      _ ≤ (128 * A / ell ^ 2) * J := by
        apply mul_le_mul_of_nonneg_right _ hJ0
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hell)
          (sq_le_sq₀ hell.le hd.le |>.mpr hsep)
  have hjSum : |∑ i, strengths i * CenteredStreamRate.centeredRate (μ i t)
      (ParametricStreamFunction.stream (Function.uncurry (exterior μ u)) (centroid (μ i) t))
      (Function.uncurry (exterior μ u)) t (pointVelocity μ u t i)| ≤ B * J := by
    have hh := RigidEnergyRateEstimate.abs_signed_sum_le strengths
      (fun i => CenteredStreamRate.centeredRate (μ i t)
      (ParametricStreamFunction.stream (Function.uncurry (exterior μ u)) (centroid (μ i) t)) (Function.uncurry (exterior μ u)) t
        (pointVelocity μ u t i)) (fun i => CorrectedEnergyStatic.variance (μ i t))
      (Fin.forall_fin_two.mpr ⟨by norm_num [strengths],by norm_num [strengths]⟩) (fun i => (hj i).2.2)
    simpa only [Fin.sum_univ_two, J] using hh
  refine ⟨fun i => (hj i).1, ?_⟩
  unfold radialSourceRate
  calc
    _ ≤ B * J + (128 * A / ell ^ 2) * J :=
      (abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hjSum) hc)
    _ ≤ (1 + 128 / ell ^ 2) * (A + B) * J := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hJ0
      have hp : 0 ≤ 128 / ell ^ 2 := by positivity
      rw [show 128 * A / ell ^ 2 = (128 / ell ^ 2) * A by ring]
      nlinarith [mul_nonneg hp hB]

end EulerLean.Patch.NeutralPairEnergyRateC1
