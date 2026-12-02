/-
ONE actual common centroid/shape Galerkin subsequence, source PDF86.
The positive time interval is chosen before every cutoff from actual
exterior data. The curves are the constructed ORIGINAL coupled REAL ODE
curves, not prescribed centroid paths. Shape compactness comes from the
genuine moving norm and fixed-radius derivative bound; the further actual
centroid extraction preserves the SAME shape limit and every physical
coefficient. The final subsequence is fixed before ALL times and modes.
No derivative of either limit, nonlinear RHS convergence, contour PDE or
identification with the transported patch is asserted.
-/
import EulerLean.Patch.WienerGalerkinCentroidCompactness

noncomputable section
namespace EulerLean.Patch.WienerGalerkinCommonCompactness
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerTimeCompactness
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem exists_common_subsequence (ε : ℝ) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4) :
    ∃ T>0,η^2*T≤P ∧ ∃ γ : (N : ℕ) → ℝ → states N,
      (∀ N,γ N 0=diskState N b ∧ ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T) ∧
        ∀ t∈Icc (0:ℝ) T,
          HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t ∧
          ‖((γ N t:State N).2:E)‖<1/64 ∧ ‖(γ N t:State N).1-b‖<r) ∧
      ∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,∃ φ : ℕ → ℕ,StrictMono φ ∧
        (∀ t,Summable (fun m => weight (1/64) 2 m*‖coefficients (weight (1/64) 2) (z t) m‖) ∧
          wienerNorm (1/64) 2 (coefficients (weight (1/64) 2) (z t))=‖z t‖) ∧
        (∀ m,TendstoUniformly (fun n (t:Time T) =>
          coefficients (weight 0 1) ((γ (φ n) t:State (φ n)).2:E) m)
          (fun t => coefficients (weight (1/64) 2) (z t) m) atTop) ∧
        TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator (by norm_num : (1/64:ℝ)<1/32) 1
          (lift (1/32) (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop ∧
        TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop := by
  obtain ⟨T,hT,hTP,γ,hγ,z,φ,hφ,hsum,hcoeff,hshape⟩ :=
    WienerGalerkinShapeCompactness.exists_actual_subsequence ε hP hS hconv hV hDV hdiv hcurl
      hr hR hA0 hballs hA hη hηR
  obtain ⟨c,ψ,hψ,hcenter⟩ := WienerGalerkinCentroidCompactness.exists_centroid_subsequence hT.le
    hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ (fun N => (hγ N).1)
    (fun N t ht => ⟨((hγ N).2.2 t ht).1,((hγ N).2.2 t ht).2.1.le,((hγ N).2.2 t ht).2.2⟩) φ
  refine ⟨T,hT,hTP,γ,hγ,z,c,φ ∘ ψ,hφ.comp hψ,hsum,?_,?_,hcenter⟩
  · intro m U hU
    exact hψ.tendsto_atTop.eventually (hcoeff m U hU)
  · intro U hU
    exact hψ.tendsto_atTop.eventually (hshape U hU)

end EulerLean.Patch.WienerGalerkinCommonCompactness
