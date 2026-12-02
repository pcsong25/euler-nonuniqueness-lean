/-
Actual compactness of a PROVIDED small-threshold finite coupled family,
source PDF86--87. The original finite ODE, genuine analytic first-norm
cap and actual centroid confinement derive uniform derivative bounds.
True radius-tail compactness constructs a shape subsequence; the actual
centroid jets then refine it ONCE. Both limits retain the SAME supplied
finite curves and physical coefficients, with literal initial graph and
center. No finite producer is called or replaced inside this lemma.

Only instantaneous exterior bounds occur. A reference kappa/8 order-two
limit is used for identification; retained moving bounds of the original
family can subsequently recover ANY strict target below kappa. No larger
strip, reverse restriction, time-derivative oracle, material bound along
approximants, contour transport or uniform continuation is assumed.
-/
import EulerLean.Patch.WienerGalerkinInitialShapeCompactness
import EulerLean.Patch.WienerGalerkinInitialCentroidCompactness

noncomputable section
namespace EulerLean.Patch.WienerSmallThresholdFamilyCompactness
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
local notation "E"=>Space ℤ

theorem exists_common_subsequence {κ T P eStop:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) (hT:0≤T)
    (hStop0:0≤eStop) (hStop64:eStop≤1/64) (ε:ℝ)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:WienerProjections.low g₀=0)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S) {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV:∀t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv:∀t∈Icc 0 P,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl:∀t∈Icc 0 P,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η:ℝ} (hR:0<R) (hA0:0≤A)
    (hballs:∀c∈closedBall b r,closedBall c R⊆S)
    (hA:∀t∈Icc 0 P,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη:0<η) (hηR:η≤R/4) (hTP:η^2*T≤P)
    (γ:(N:ℕ)→ℝ→states N)
    (hinit:∀N,γ N 0=WienerGalerkinInitialCurve.initialState N b
      (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
      (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal))
    (hγ:∀N t,t∈Icc (0:ℝ) T→
      HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t ∧
      ‖(γ N t:State N).1-b‖<r)
    (hCap:∀N t,t∈Icc (0:ℝ) T→‖lift (κ/2) N ((γ N t:State N).2:E)‖≤eStop):
    ∃z:Time T→ᵇ E,∃c:Time T→ᵇ Plane,∃φ:ℕ→ℕ,StrictMono φ ∧
      (∀t,Summable (fun m=>weight (κ/8) 2 m*‖coefficients (weight (κ/8) 2) (z t) m‖) ∧
        wienerNorm (κ/8) 2 (coefficients (weight (κ/8) 2) (z t))=‖z t‖) ∧
      (∀m,TendstoUniformly (fun n (t:Time T)=>coefficients (weight 0 1)
        ((γ (φ n) t:State (φ n)).2:E) m) (fun t=>coefficients (weight (κ/8) 2) (z t) m) atTop) ∧
      TendstoUniformly (fun n (t:Time T)=>WienerDerivativeGain.operator
        (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) 1
        (lift (κ/4) (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop ∧
      TendstoUniformly (fun n (t:Time T)=>(γ (φ n) t:State (φ n)).1) c atTop ∧
      Continuous (fun t:Time T=>WienerGalerkinLimitGeometry.toBase
        (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t)) ∧
      (∀t,WienerReality.reality (WienerGalerkinLimitGeometry.toBase
          (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t))=
          WienerGalerkinLimitGeometry.toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t) ∧
        WienerProjections.low (WienerGalerkinLimitGeometry.toBase
          (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t))=0 ∧
        ‖WienerGalerkinLimitGeometry.toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num)) (z t)‖≤eStop) ∧
      WienerGalerkinLimitGeometry.toBase (show 0≤κ/8 from div_nonneg hκ.le (by norm_num))
        (z ⟨0,le_rfl,hT⟩)=WienerRadiusRestriction.radiusOperator hκ.le 1 g₀ ∧ c ⟨0,le_rfl,hT⟩=b:=by
  have hBase (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) T):‖((γ N t:State N).2:E)‖≤eStop:=by
    have hh:=WienerChartRadiusCompatibility.norm_radius_le
      (show 0≤κ/2 from div_nonneg hκ.le (by norm_num)) (lift (κ/2) N ((γ N t:State N).2:E))
    rw [restriction_lift,projection_eq_of_range] at hh
    exact hh.trans (hCap N t ht)
  have hphys (t:ℝ) (ht:t∈Icc (0:ℝ) T):η^2*t∈Icc (0:ℝ) P:=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)).trans hTP⟩
  let G (N:ℕ) (t:ℝ):=lift (κ/4) N ((γ N t:State N).2:E)
  let DG (N:ℕ) (t:ℝ):=stateOperator (κ/4) N
    (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t))
  let B:ℝ:=2000*A*η^2
  have hB:0≤B:=by dsimp only [B];positivity
  let L:ℝ≥0:=⟨(513*|ε|+B)*WienerDerivativeGain.gainConstant (κ/4) (κ/2)*eStop+B,by
    have hGain:=(WienerDerivativeGain.gainConstant_pos (by linarith : κ/4<κ/2)).le
    positivity⟩
  have hd (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) T):HasDerivWithinAt (G N) (DG N t) (Icc 0 T) t:=
    (hasDerivAt_path (κ/4) (hγ N t ht).1).hasDerivWithinAt
  have hL (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) T):‖DG N t‖≤L:=
    WienerGalerkinFixedRadiusRate.field_bound (by linarith : 0≤κ/4) (by linarith : κ/4≤1/4)
      (by linarith : κ/4<κ/2) N (γ N t) η ε t V hStop64 (hCap N t ht)
      hS (hDV _ (hphys t ht)) (hdiv _ (hphys t ht)) (hcurl _ (hphys t ht)) hR hA0
      (hballs _ (ball_subset_closedBall (mem_ball_iff_norm.mpr (hγ N t ht).2)))
      (fun x hx=>hA _ (hphys t ht) x (hballs _ (ball_subset_closedBall
        (mem_ball_iff_norm.mpr (hγ N t ht).2)) (sphere_subset_closedBall hx))) hη hηR
  have h0 (N:ℕ):‖G N 0‖≤‖g₀‖:=by
    have hi:‖lift κ N ((γ N 0:State N).2:E)‖≤‖g₀‖:=by
      rw [hinit N]
      exact WienerGalerkinInitialProjection.initial_norm_bound hκ.le N g₀
    exact (norm_lift_mono (by linarith : κ/4≤κ) N _).trans hi
  obtain ⟨z,φ,hφ,_,_,hsum,hcoeff,hu⟩:=WienerTimeDerivativeGain.exists_uniformly_convergent_subsequence_gain
    (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) 1 hT L G DG hd hL h0
  have hCoeff (m:ℤ):TendstoUniformly (fun n (t:Time T)=>coefficients (weight 0 1)
      ((γ (φ n) t:State (φ n)).2:E) m) (fun t=>coefficients (weight (κ/8) 2) (z t) m) atTop:=by
    have he (N:ℕ) (t:Time T):coefficients (weight (κ/4) 1) (G N t)=
        coefficients (weight 0 1) ((γ N t:State N).2:E):=by
      dsimp only [G]
      rw [coefficients_lift,←WienerFiniteHighBand.coefficients_projection 0 1 N
        ((γ N t:State N).2:E),projection_eq_of_range]
    simpa only [he] using hcoeff m
  have hcenter₀ (N:ℕ):(γ N 0:State N).1=b:=by rw [hinit N];rfl
  obtain ⟨c,ψ,hψ,hcenter⟩:=WienerGalerkinInitialCentroidCompactness.exists_centroid_subsequence hT
    hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR hTP γ hcenter₀
    (fun N t ht=>⟨(hγ N t ht).1,(hBase N t ht).trans hStop64,(hγ N t ht).2⟩) φ
  have hShape:TendstoUniformly (fun n (t:Time T)=>WienerDerivativeGain.operator
      (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) 1
      (lift (κ/4) ((φ∘ψ) n) ((γ ((φ∘ψ) n) t:State ((φ∘ψ) n)).2:E))) z atTop:=by
    intro U hU
    exact hψ.tendsto_atTop.eventually (hu U hU)
  have hGeometry:=WienerGalerkinInitialLimitGeometry.limit_geometry
    (show 0≤κ/8 from div_nonneg hκ.le (by norm_num))
    (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) hT hκ
    g₀ hReal hHigh γ (φ∘ψ) (hφ.comp hψ) b hinit
    (fun N t ht=>(hBase N t ht).trans hStop64) hShape
  have hBaseConv:=WienerGalerkinLimitGeometry.uniform_base_convergence
    (show 0≤κ/8 from div_nonneg hκ.le (by norm_num))
    (show κ/8<κ/4 from div_lt_div_of_pos_left hκ (by norm_num) (by norm_num)) γ (φ∘ψ) hShape
  have hc₀:c ⟨0,le_rfl,hT⟩=b:=by
    have hh:=hcenter.tendsto_at (⟨0,le_rfl,hT⟩:Time T)
    have hh':Tendsto (fun _:ℕ=>b) atTop (𝓝 (c ⟨0,le_rfl,hT⟩)):=by simpa only [hcenter₀] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  refine ⟨z,c,φ∘ψ,hφ.comp hψ,hsum,?_,hShape,hcenter,hGeometry.1,?_,hGeometry.2.2,hc₀⟩
  · intro m U hU
    exact hψ.tendsto_atTop.eventually (hCoeff m U hU)
  · intro t
    refine ⟨(hGeometry.2.1 t).1,(hGeometry.2.1 t).2.1,?_⟩
    exact le_of_tendsto (hBaseConv.tendsto_at t).norm
      (Eventually.of_forall (fun n=>hBase ((φ∘ψ) n) t t.property))

end EulerLean.Patch.WienerSmallThresholdFamilyCompactness
