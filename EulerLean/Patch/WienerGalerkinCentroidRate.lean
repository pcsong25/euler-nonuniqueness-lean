/-
Actual centroid jets and cutoff-independent speed of the SAME finite
coupled Galerkin curve. The field uses eta times the literal patch mean;
its unit-mass centered chart gives the eta^2 physical time scale. The
actual centered-mean bound controls the deviation from eta^2 V(b), with
no assigned centroid orbit, average certificate or speed bound.
-/
import EulerLean.Patch.WienerGalerkinCoefficientPath

noncomputable section
namespace EulerLean.Patch.WienerGalerkinCentroidRate
open Set Filter Metric Euler WeightedWienerSpace WienerFiniteHighBand WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState RadialExteriorOperator
local notation "E" => Space ℤ

def centerMap (N : ℕ) : states N →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane (projection N).toLinearMap.range).comp (states N).subtypeL

theorem hasDerivAt_center {N : ℕ} {γ : ℝ → states N} {ρ η ε t : ℝ} (hρ : 0≤ρ)
    {V : ℝ → Plane → Plane} (hγ : HasDerivAt γ (realField hρ η ε V N t (γ t)) t) :
    HasDerivAt (fun u => (γ u:State N).1)
      (η • mean η (V (η^2*t)) (γ t:State N).1 (graph hρ N ((γ t:State N).2:E))) t := by
  exact @HasFDerivAt.comp_hasDerivAt ℝ _ (states N) (states N).normedAddCommGroup
    (states N).normedSpace Plane inferInstance inferInstance γ
    (realField hρ η ε V N t (γ t)) t
    (centerMap N) (centerMap N) (centerMap N).hasFDerivAt hγ

theorem centroid_velocity_bound {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E)
    (hg : ‖g‖≤1/64) (hr : WienerReality.reality g=g)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η U : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (hU : ‖V b‖≤U) :
    ‖η • mean η V b (graph hρ N g)‖≤η^2*(U+2*A*η) := by
  have hPg := (norm_projection_le N g).trans hg
  have hPr : WienerReality.reality (projection N g)=projection N g := by rw [projection_reflection,hr]
  have hc := (RadialCenteredExteriorBound.chart_bounds hρ (projection N g) hPg (projection_low N g) hPr
    hS hconv hV hdiv hcurl hR hball hA hη hηR).1
  change ‖mean η V b (graph hρ N g)-η • V b‖≤2*A*η^2 at hc
  have hm : ‖mean η V b (graph hρ N g)‖≤2*A*η^2+η*U := by
    have hn := norm_add_le (mean η V b (graph hρ N g)-η • V b) (η • V b)
    rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg hη.le] at hn
    have hu := mul_le_mul_of_nonneg_left hU hη.le
    linarith only [hn,hc,hu]
  rw [norm_smul,Real.norm_of_nonneg hη.le]
  exact (mul_le_mul_of_nonneg_left hm hη.le).trans_eq (by ring)

end EulerLean.Patch.WienerGalerkinCentroidRate
