/-
Actual derivative-right-side convergence for the SAME coupled Galerkin
curves and common centroid/shape limits, source PDF86. Every source
coefficient admissibility and limiting-center ball guard is derived from
the real finite states, the true common convergence and the supplied
local physical data. No nonlinear/mean/RHS convergence is an input.
This prepares the primary derivative-limit theorem; it does not by
itself assert a time derivative of the limit or a transported-patch PDE.
-/
import EulerLean.Patch.WienerGalerkinRhsConvergence

noncomputable section
namespace EulerLean.Patch.WienerGalerkinActualRhsLimit
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerFiniteHighBand WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerGalerkinLimitGeometry
open WienerTimeCompactness WienerGalerkinRhsConvergence
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

def lifted {ρ σ T : ℝ} (hrs : ρ<σ) (γ : (N : ℕ) → ℝ → states N) (φ : ℕ → ℕ)
    (n : ℕ) (t : Time T) : E :=
  WienerDerivativeGain.operator hrs 1 (lift σ (φ n) ((γ (φ n) t:State (φ n)).2:E))

def modeField {ρ T : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (z : Time T → E) (c : Time T → Plane) (m : ℤ) (t : Time T) : ℂ :=
  if 2≤|(m:ℝ)| then rhs hρ η ε (V (η^2*t)) (c t) (z t) m else 0

def centerField {ρ T : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : ℝ → Plane → Plane)
    (z : Time T → E) (c : Time T → Plane) (t : Time T) : Plane :=
  η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
    (WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hρ (z t)))

theorem actual_rhs_convergence {ρ σ T P : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (hT : 0≤T)
    (ε : ℝ) {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hzero : ∀ N,γ N 0=WienerGalerkinDiskState.diskState N b)
    (hdata : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r)
    (z : Time T →ᵇ E) (c : Time T →ᵇ Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hshape : TendstoUniformly (lifted hrs γ φ) z atTop)
    (hcenter : TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop) :
    (∀ m,TendstoUniformly (fun n (t:Time T) => coefficients (weight 0 1)
      (shapeField (by norm_num : (0:ℝ)≤0) η ε (V (η^2*t)) (φ n)
        (γ (φ n) t:State (φ n)).1 ((γ (φ n) t:State (φ n)).2:E)) m)
      (modeField hρ η ε V z c m) atTop) ∧
    TendstoUniformly (fun n (t:Time T) => η • RadialExteriorOperator.mean η (V (η^2*t))
      (γ (φ n) t:State (φ n)).1 (graph (by norm_num : (0:ℝ)≤0) (φ n) ((γ (φ n) t:State (φ n)).2:E)))
      (centerField hρ η V z c) atTop := by
  have htime (t : Time T) : η^2*(t:ℝ)∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) t.property.1,(mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg η)).trans hTP⟩
  have hbase := uniform_base_convergence hρ hrs γ φ hshape
  have hgeom := limit_geometry hρ hrs hT γ φ b hzero (fun N t ht => (hdata N t ht).1) hshape
  have hlow (N : ℕ) (t : Time T) : low ((γ N t:State N).2:E)=0 := by
    rw [← projection_eq_of_range N (γ N t:State N).2]
    exact projection_low _ _
  have hgood (N : ℕ) (t : Time T) : ‖((γ N t:State N).2:E)‖≤1/64 ∧
      low ((γ N t:State N).2:E)=0 ∧ WienerReality.reality ((γ N t:State N).2:E)=((γ N t:State N).2:E) :=
    ⟨(hdata N t t.property).1,hlow N t,(mem_states_iff _ _).mp (γ N t).property⟩
  have hFgood (n : ℕ) (t : Time T) : ‖toBase hρ (lifted hrs γ φ n t)‖≤1/64 ∧
      low (toBase hρ (lifted hrs γ φ n t))=0 ∧
      WienerReality.reality (toBase hρ (lifted hrs γ φ n t))=toBase hρ (lifted hrs γ φ n t) := by
    dsimp only [lifted]
    rw [toBase_gain_lift]
    exact hgood (φ n) t
  have hzgood (t : Time T) : ‖toBase hρ (z t)‖≤1/64 ∧ low (toBase hρ (z t))=0 ∧
      WienerReality.reality (toBase hρ (z t))=toBase hρ (z t) :=
    ⟨(hgeom.2.1 t).2.2,(hgeom.2.1 t).2.1,(hgeom.2.1 t).1⟩
  have hB (n : ℕ) (t : Time T) : closedBall (γ (φ n) t:State (φ n)).1 R⊆S :=
    hballs _ (mem_closedBall_iff_norm.mpr (hdata (φ n) t t.property).2)
  have hc (t : Time T) : closedBall (c t) R⊆S := by
    apply hballs
    apply mem_closedBall_iff_norm.mpr
    exact le_of_tendsto ((hcenter.tendsto_at t).sub_const b).norm
      (Eventually.of_forall (fun n => (hdata (φ n) t t.property).2))
  have hmode := uniform_rhs hρ φ hφ ε hS hconv (fun t => hDV _ (htime t))
    (fun t => hdiv _ (htime t)) (fun t => hcurl _ (htime t)) hR hA0 (fun t => hA _ (htime t))
    hη hηR z.continuous hFgood hzgood hB hc hshape hcenter
  refine ⟨?_,?_⟩
  · intro m
    have heq (n : ℕ) (t : Time T) := congrFun
      (finite_field_eq hρ hrs η ε (V (η^2*t)) (φ n) (γ (φ n) t:State (φ n)).1 (γ (φ n) t:State (φ n)).2) m
    change TendstoUniformly _ (fun t:Time T => if 2≤|(m:ℝ)| then
      rhs hρ η ε (V (η^2*t)) (c t) (z t) m else 0) atTop
    simpa only [← heq,lifted] using hmode m
  · have hm := WienerExteriorCoefficientLimit.uniform_mean (by norm_num : (0:ℝ)≤0) hS hconv
      (fun t => hDV _ (htime t)) (fun t => hdiv _ (htime t)) (fun t => hcurl _ (htime t))
      hR hA0 (fun t => hA _ (htime t)) hη hηR (fun n t => hgood (φ n) t) hzgood hB hc hbase hcenter
    let L : Plane →L[ℝ] Plane := η • ContinuousLinearMap.id ℝ Plane
    have hL (x : Plane) : L x=η • x := rfl
    have hGraph (n : ℕ) (t : Time T) : graph (by norm_num : (0:ℝ)≤0) (φ n) ((γ (φ n) t:State (φ n)).2:E)=
        WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) ((γ (φ n) t:State (φ n)).2:E) := by
      rw [graph,projection_eq_of_range]
    change TendstoUniformly _ (fun t:Time T => η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
      (WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase hρ (z t)))) atTop
    simpa only [Function.comp_def,hL,hGraph] using L.uniformContinuous.comp_tendstoUniformly hm

end EulerLean.Patch.WienerGalerkinActualRhsLimit
