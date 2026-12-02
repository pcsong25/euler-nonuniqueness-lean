/-
The literal coupled shape right side and its actual Galerkin limit,
source PDF85-86. The fixed-radius reweighting retains the SAME physical
coefficients and selected chart. Exact algebra identifies each finite
original shape field with the finite high mask of the actual self and
exterior coefficients. Their proved genuine nonlinear convergence then
passes through that mask on ONE common strict subsequence. No right-side
convergence, coefficient ODE or contour evolution is assumed.
-/
import EulerLean.Patch.WienerGalerkinModeLimit

noncomputable section
namespace EulerLean.Patch.WienerGalerkinRhsConvergence
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinLimitGeometry
open scoped Topology
local notation "E" => Space ℤ

def rhs {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : Plane → Plane) (b : Plane) (g : E) (m : ℤ) : ℂ :=
  WienerSelfCoefficientLimit.selfCoefficient hρ ε g m+
    WienerExteriorCoefficientLimit.coefficient (by norm_num : (0:ℝ)≤0) η V b (toBase hρ g) m

theorem finite_field_eq {ρ σ : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (η ε : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : (projection N).toLinearMap.range) :
    coefficients (weight 0 1) (shapeField (by norm_num : (0:ℝ)≤0) η ε V N b (g:E))=
      truncate N (rhs hρ η ε V b (WienerDerivativeGain.operator hrs 1 (lift σ N (g:E)))) := by
  rw [shapeField,WeightedWienerAlgebra.coefficients_add,WienerSelfGalerkin.coefficients_selfField,
    coefficients_exteriorField,WienerSelfGalerkin.selfCoefficients]
  have hPg : projection N (g:E)=g := projection_eq_of_range N g
  rw [hPg]
  rw [exteriorCoefficients,← WienerCoupledGalerkinBounds.truncate_add]
  congr 1
  funext m
  simp only [rhs,WienerSelfCoefficientLimit.selfCoefficient,toBase_gain_lift hρ hrs,
    Pi.add_apply,graph,hPg,WienerExteriorCoefficientLimit.coefficient]

theorem hasDerivAt_mode {ρ σ : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ)
    {N : ℕ} {γ : ℝ → states N} {η ε t : ℝ} {V : ℝ → Plane → Plane}
    (hγ : HasDerivAt γ (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ t)) t)
    (hg : ‖((γ t:State N).2:E)‖≤1/64) {S : Set Plane} (hV : ContinuousOn (V (η^2*t)) S)
    {R : ℝ} (hball : closedBall (γ t:State N).1 R⊆S) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    HasDerivAt (WienerGalerkinCoefficientPath.coefficientPath γ m)
      (truncate N (rhs hρ η ε (V (η^2*t)) (γ t:State N).1
        (WienerDerivativeGain.operator hrs 1 (lift σ N ((γ t:State N).2:E)))) m) t := by
  apply (WienerGalerkinCoefficientPath.hasDerivAt_coefficient hγ hg hV hball hη hηR m).congr_deriv
  exact congrFun (finite_field_eq hρ hrs η ε (V (η^2*t)) N (γ t:State N).1 (γ t:State N).2) m

theorem uniform_rhs {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {ρ : ℝ} (hρ : 0≤ρ) (φ : ℕ → ℕ) (hφ : StrictMono φ) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : α → Plane → Plane}
    (hV : ∀ a,DifferentiableOn ℝ (V a) S)
    (hdiv : ∀ a,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V a) x)=0)
    (hcurl : ∀ a,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V a) x)=0)
    {R A η : ℝ} (hR : 0<R) (hA0 : 0≤A) (hA : ∀ a,∀ x∈S,‖fderiv ℝ (V a) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    {F : ℕ → α → E} {z : α → E} {B : ℕ → α → Plane} {c : α → Plane} (hzC : Continuous z)
    (hF : ∀ n a,‖toBase hρ (F n a)‖≤1/64 ∧ WienerProjections.low (toBase hρ (F n a))=0 ∧
      WienerReality.reality (toBase hρ (F n a))=toBase hρ (F n a))
    (hz : ∀ a,‖toBase hρ (z a)‖≤1/64 ∧ WienerProjections.low (toBase hρ (z a))=0 ∧
      WienerReality.reality (toBase hρ (z a))=toBase hρ (z a))
    (hB : ∀ n a,closedBall (B n a) R⊆S) (hc : ∀ a,closedBall (c a) R⊆S)
    (hchart : TendstoUniformly F z atTop) (hcenter : TendstoUniformly B c atTop) (m : ℤ) :
    TendstoUniformly (fun n a => truncate (φ n) (rhs hρ η ε (V a) (B n a) (F n a)) m)
      (fun a => if 2≤|(m:ℝ)| then rhs hρ η ε (V a) (c a) (z a) m else 0) atTop := by
  have hbase := (toBase hρ).uniformContinuous.comp_tendstoUniformly hchart
  have hE := WienerExteriorCoefficientLimit.uniform_coefficient (by norm_num : (0:ℝ)≤0)
    hS hconv hV hdiv hcurl hR hA0 hA hη hηR hF hz hB hc hbase hcenter
  have hN := WienerSelfCoefficientLimit.uniform_self hρ ε hzC
    (fun n a => ⟨(hF n a).1,(hF n a).2.1⟩) (fun a => ⟨(hz a).1,(hz a).2.1⟩) hchart
  have hTotal := hN.add hE
  apply WienerGalerkinModeLimit.uniform_truncate_mode φ hφ
  intro k
  exact hTotal.comp (fun a => (a,k))

end EulerLean.Patch.WienerGalerkinRhsConvergence
