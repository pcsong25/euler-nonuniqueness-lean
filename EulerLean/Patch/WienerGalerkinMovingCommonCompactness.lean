/-
The actual nonzero-initial common Galerkin limit WITH its ORIGINAL
moving-strip finite-family bounds retained, source PDF86--87. Available
initial sigma is the only analytic strip. The same positive horizon,
finite curves and slope v are chosen before ALL cutoffs, and ONE common
shape/centroid subsequence is fixed before ALL times and modes.
Crucially the literal sigma-v*t norm bound is exported for these SAME
curves. A later shorter prefix may therefore recover continuous analytic
states at ANY target rho<sigma by genuine finite-sum bounds and strict-gap
uniform coefficient limits. No reverse restriction, larger initial strip,
near-sigma continuity or continuation theorem is asserted here.
-/
import EulerLean.Patch.WienerGalerkinInitialUniformExistence
import EulerLean.Patch.WienerGalerkinFixedRadiusRate
import EulerLean.Patch.WienerTimeDerivativeGain
import EulerLean.Patch.WienerGalerkinInitialLimitGeometry
import EulerLean.Patch.WienerGalerkinInitialCentroidCompactness

noncomputable section
namespace EulerLean.Patch.WienerGalerkinMovingCommonCompactness
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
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
    ∃ (T:ℝ) (hT:0<T),η^2*T≤P ∧ ∃ v>0,
      (∀t∈Icc (0:ℝ) T,σ/2≤σ-v*t ∧ σ-v*t≤σ) ∧ ∃ γ : (N : ℕ) → ℝ → states N,
      (∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
          (WienerRadiusRestriction.radiusOperator hσ.le 1 g₀)
          (WienerChartRadiusCompatibility.preserves_reality hσ.le g₀ hReal) ∧ ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T) ∧
        ∀ t∈Icc (0:ℝ) T,
          HasDerivAt (γ N) (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t ∧
          ‖((γ N t:State N).2:E)‖<1/64 ∧ ‖(γ N t:State N).1-b‖<r ∧
          ‖lift (σ-v*t) N ((γ N t:State N).2:E)‖≤‖g₀‖+2000*A*η^2*t) ∧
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
  obtain ⟨T₀,hT₀,hTP,v,hv,hρ,hcurves⟩ := WienerGalerkinInitialUniformExistence.exists_uniform_curves
    ε hσ hσmax g₀ hReal hP hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR hInitialSmall
  choose γ hγ₀ hγC hγ using hcurves
  let B := 2000*A*η^2
  have hB : 0≤B := by dsimp only [B]; positivity
  let T := min T₀ (1/(128*(B+1)))
  have hT : 0<T := lt_min hT₀ (by positivity)
  have hTT : T≤T₀ := min_le_left _ _
  have hBT : B*T≤1/128 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<128*(B+1))).mp (min_le_right T₀ (1/(128*(B+1))))
    have hn := mul_nonneg hB hT.le
    nlinarith only [hh,hn,hT]
  have ht₀ (t : ℝ) (ht : t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) T₀ := ⟨ht.1,ht.2.trans hTT⟩
  have hphys (t : ℝ) (ht : t∈Icc (0:ℝ) T) : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left (ht₀ t ht).2 (sq_nonneg η)).trans hTP⟩
  have hg0 : ‖g₀‖≤1/8192 :=
    hInitialSmall.trans (by have hh:=min_le_right (r/8) (1/1024:ℝ); linarith)
  have hlarge (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : ‖lift (σ/2) N ((γ N t:State N).2:E)‖≤1/64 := by
    have hh := (norm_lift_mono (hρ t (ht₀ t ht)).1 N _).trans (hγ N t (ht₀ t ht)).2.2.2
    have hb := (mul_le_mul_of_nonneg_left ht.2 hB).trans hBT
    change B*t≤1/128 at hb
    linarith only [hh,hb,hg0]
  let G (N : ℕ) (t : ℝ) := lift (σ/4) N ((γ N t:State N).2:E)
  let DG (N : ℕ) (t : ℝ) := stateOperator (σ/4) N
    (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t))
  let L : ℝ≥0 := ⟨(513*|ε|+B)*WienerDerivativeGain.gainConstant (σ/4) (σ/2)*(1/64)+B,by
    have hg := (WienerDerivativeGain.gainConstant_pos (by linarith : σ/4<σ/2)).le
    positivity⟩
  have hd (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : HasDerivWithinAt (G N) (DG N t) (Icc 0 T) t :=
    (hasDerivAt_path (σ/4) (hγ N t (ht₀ t ht)).1).hasDerivWithinAt
  have hL (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : ‖DG N t‖≤L := by
    have hp := hγ N t (ht₀ t ht)
    exact WienerGalerkinFixedRadiusRate.field_bound (by linarith : (0:ℝ)≤σ/4)
      (by linarith : σ/4≤1/4) (by linarith : σ/4<σ/2)
      N (γ N t) η ε t V le_rfl (hlarge N t ht) hS (hDV _ (hphys t ht))
      (hdiv _ (hphys t ht)) (hcurl _ (hphys t ht)) hR hA0
      (hballs _ (ball_subset_closedBall (mem_ball_iff_norm.mpr hp.2.2.1)))
      (fun x hx => hA _ (hphys t ht) x ((hballs _ (ball_subset_closedBall
        (mem_ball_iff_norm.mpr hp.2.2.1))) (sphere_subset_closedBall hx))) hη hηR
  have h0 (N : ℕ) : ‖G N 0‖≤‖g₀‖ := by
    have hi : ‖lift σ N ((γ N 0:State N).2:E)‖≤‖g₀‖ := by
      rw [hγ₀ N]
      exact WienerGalerkinInitialProjection.initial_norm_bound hσ.le N g₀
    exact (norm_lift_mono (by linarith : σ/4≤σ) N _).trans hi
  obtain ⟨z,φ,hφ,_,_,hsum,hcoeff,hu⟩ := WienerTimeDerivativeGain.exists_uniformly_convergent_subsequence_gain
    (show σ/8<σ/4 from div_lt_div_of_pos_left hσ (by norm_num) (by norm_num)) 1 hT.le L G DG hd hL h0
  have hgeometry := WienerGalerkinInitialLimitGeometry.limit_geometry
    (show 0≤σ/8 from div_nonneg hσ.le (by norm_num)) (show σ/8<σ/4 from div_lt_div_of_pos_left hσ (by norm_num) (by norm_num)) hT.le hσ g₀ hReal hHigh γ φ hφ b hγ₀
    (fun N t ht => (hγ N t (ht₀ t ht)).2.1.le) hu
  have hcenter₀ (N:ℕ):(γ N 0:State N).1=b := by rw [hγ₀ N]; rfl
  obtain ⟨c,ψ,hψ,hcenter⟩ := WienerGalerkinInitialCentroidCompactness.exists_centroid_subsequence hT.le
    hS hconv hV hDV hdiv hcurl hR hA0 hballs hA hη hηR
    ((mul_le_mul_of_nonneg_left hTT (sq_nonneg η)).trans hTP) γ hcenter₀
    (fun N t ht => ⟨(hγ N t (ht₀ t ht)).1,(hγ N t (ht₀ t ht)).2.1.le,(hγ N t (ht₀ t ht)).2.2.1⟩) φ
  have hc₀:c ⟨0,le_rfl,hT.le⟩=b := by
    have hh:=hcenter.tendsto_at (⟨0,le_rfl,hT.le⟩:Time T)
    have hh':Tendsto (fun _:ℕ=>b) atTop (𝓝 (c ⟨0,le_rfl,hT.le⟩)):=by
      simpa only [hcenter₀] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  have hu':TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator
      (show σ/8<σ/4 from div_lt_div_of_pos_left hσ (by norm_num) (by norm_num)) 1
      (lift (σ/4) (φ (ψ n)) ((γ (φ (ψ n)) t:State (φ (ψ n))).2:E))) z atTop := by
    intro U hU
    exact hψ.tendsto_atTop.eventually (hu U hU)
  refine ⟨T,hT,(mul_le_mul_of_nonneg_left hTT (sq_nonneg η)).trans hTP,v,hv,
    (fun t ht=>hρ t (ht₀ t ht)),γ,?_,z,c,φ∘ψ,hφ.comp hψ,hsum,?_,hu',
    hgeometry.1,hgeometry.2.1,hgeometry.2.2,hcenter,hc₀⟩
  · intro N
    refine ⟨hγ₀ N,(hγC N).mono (fun t ht => ?_),fun t ht => ?_⟩
    · constructor <;> linarith only [ht.1,(ht₀ t ht).2]
    · exact ⟨(hγ N t (ht₀ t ht)).1,(hγ N t (ht₀ t ht)).2.1,
        (hγ N t (ht₀ t ht)).2.2.1,(hγ N t (ht₀ t ht)).2.2.2⟩
  · intro m
    have he (N : ℕ) (t : Time T) : coefficients (weight (σ/4) 1) (G N t)=
        coefficients (weight 0 1) ((γ N t:State N).2:E) := by
      dsimp only [G]
      rw [coefficients_lift,← WienerFiniteHighBand.coefficients_projection 0 1 N
        ((γ N t:State N).2:E),projection_eq_of_range]
    have hh:TendstoUniformly (fun n (t:Time T)=>
        coefficients (weight 0 1) ((γ (φ n) t:State (φ n)).2:E) m)
        (fun t=>coefficients (weight (σ/8) 2) (z t) m) atTop:=by
      simpa only [he] using hcoeff m
    intro U hU
    exact hψ.tendsto_atTop.eventually (hh U hU)



end EulerLean.Patch.WienerGalerkinMovingCommonCompactness
