/-
ONE common nonzero-initial centroid/shape Galerkin limit below the
AVAILABLE initial analytic strip, source PDF86--87. Actual finite curves
and a positive common horizon are constructed before ALL cutoffs. Genuine
shape compactness and the actual coupled centroid jets give ONE further
subsequence before ALL times/modes, preserving the SAME shape limit and
physical coefficients. Both original initial graph and center are proved
by actual projection convergence and uniqueness of limits.
No nonlinear limit equation, limit derivative, contour transport, restart
matching or uniform deformation continuation is asserted here.
-/
import EulerLean.Patch.WienerGalerkinInitialShapeCompactness
import EulerLean.Patch.WienerGalerkinInitialCentroidCompactness

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialCommonCompactness
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem exists_common_subsequence (ε : ℝ) {σ : ℝ} (hσ : 0<σ) (hσmax : σ≤1/4)
    (g₀ : E) (hReal : WienerReality.reality g₀=g₀) (hHigh : WienerProjections.low g₀=0) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη : 0<η) (hηR : η≤R/4)
    (hInitialSmall : ‖g₀‖≤min (r/8) (1/1024:ℝ)/8) :
    ∃ (T:ℝ) (hT:0<T),η^2*T≤P ∧ ∃ γ : (N : ℕ) → ℝ → states N,
      (∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hσ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hσ.le g₀ hReal) ∧ ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T) ∧
        ∀ t∈Icc (0:ℝ) T,
          HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t ∧
          ‖((γ N t:State N).2:E)‖<1/64 ∧ ‖(γ N t:State N).1-b‖<r) ∧
      ∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,∃ φ : ℕ → ℕ,StrictMono φ ∧
        (∀ t,Summable (fun m => weight (σ/8) 2 m*‖coefficients (weight (σ/8) 2) (z t) m‖) ∧
          wienerNorm (σ/8) 2 (coefficients (weight (σ/8) 2) (z t))=‖z t‖) ∧
        (∀ m,TendstoUniformly (fun n (t:Time T) =>
          coefficients (weight 0 1) ((γ (φ n) t:State (φ n)).2:E) m)
          (fun t => coefficients (weight (σ/8) 2) (z t) m) atTop) ∧
        TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator (show σ/8<σ/4 from div_lt_div_of_pos_left hσ (by norm_num) (by norm_num)) 1
          (lift (σ/4) (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop ∧
        Continuous (fun t:Time T => WienerGalerkinLimitGeometry.toBase (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (z t)) ∧
        (∀ t,WienerReality.reality (WienerGalerkinLimitGeometry.toBase (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (z t))=
          WienerGalerkinLimitGeometry.toBase (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (z t) ∧
          WienerProjections.low (WienerGalerkinLimitGeometry.toBase (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (z t))=0 ∧
          ‖WienerGalerkinLimitGeometry.toBase (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (z t)‖≤1/64) ∧
        WienerGalerkinLimitGeometry.toBase (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (z ⟨0,le_rfl,hT.le⟩)=
          WienerRadiusRestriction.radiusOperator hσ.le 1 g₀ ∧
        TendstoUniformly (fun n (t:Time T) => (γ (φ n) t:State (φ n)).1) c atTop ∧
        c ⟨0,le_rfl,hT.le⟩=b := by
  obtain ⟨T,hT,hTP,γ,hγ,z,φ,hφ,hsum,hcoeff,hshape,hgeometry⟩ :=
    WienerGalerkinInitialShapeCompactness.exists_actual_subsequence ε hσ hσmax g₀ hReal hHigh hP
      hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR hInitialSmall
  have hcenter₀ (N:ℕ):(γ N 0:State N).1=b := by rw [(hγ N).1]; rfl
  obtain ⟨c,ψ,hψ,hcenter⟩ := WienerGalerkinInitialCentroidCompactness.exists_centroid_subsequence hT.le
    hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hcenter₀
    (fun N t ht => ⟨((hγ N).2.2 t ht).1,((hγ N).2.2 t ht).2.1.le,((hγ N).2.2 t ht).2.2⟩) φ
  have hc₀:c ⟨0,le_rfl,hT.le⟩=b := by
    have hh := hcenter.tendsto_at (⟨0,le_rfl,hT.le⟩:Time T)
    have hh' : Tendsto (fun _ : ℕ => b) atTop (𝓝 (c ⟨0,le_rfl,hT.le⟩)) := by
      simpa only [hcenter₀] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  refine ⟨T,hT,hTP,γ,hγ,z,c,φ∘ψ,hφ.comp hψ,hsum,?_,?_,
    hgeometry.1,hgeometry.2.1,hgeometry.2.2,hcenter,hc₀⟩
  · intro m U hU
    exact hψ.tendsto_atTop.eventually (hcoeff m U hU)
  · intro U hU
    exact hψ.tendsto_atTop.eventually (hshape U hU)

end EulerLean.Patch.WienerGalerkinInitialCommonCompactness
