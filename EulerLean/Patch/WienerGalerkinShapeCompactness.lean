/-
An actual common-time analytic shape subsequence of the constructed
coupled REAL Galerkin curves, source PDF86. The positive horizon is fixed
before ALL cutoffs. Every coefficient jet is derived from the ORIGINAL
coupled ODE. The moving first norm supplies a larger fixed-radius bound;
the actual field estimate then gives a cutoff-independent time derivative
bound at a smaller radius. The already proved compact gain supplies ONE
subsequence, uniform in time and every physical coefficient, with a true
order-two summable limit. No time derivative of the limit or nonlinear
Galerkin limit equation is asserted. Centroid compactness and passage to
the coupled contour equation remain separate subsequent steps.
-/
import EulerLean.Patch.WienerGalerkinFixedRadiusRate
import EulerLean.Patch.WienerTimeDerivativeGain

noncomputable section
namespace EulerLean.Patch.WienerGalerkinShapeCompactness
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerGalerkinDiskState WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
local notation "E" => Space ℤ

theorem exists_actual_subsequence (ε : ℝ) {P : ℝ} (hP : 0<P)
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
      ∃ z : Time T →ᵇ E,∃ φ : ℕ → ℕ,StrictMono φ ∧
        (∀ t,Summable (fun m => weight (1/64) 2 m*‖coefficients (weight (1/64) 2) (z t) m‖) ∧
          wienerNorm (1/64) 2 (coefficients (weight (1/64) 2) (z t))=‖z t‖) ∧
        (∀ m,TendstoUniformly (fun n (t:Time T) =>
          coefficients (weight 0 1) ((γ (φ n) t:State (φ n)).2:E) m)
          (fun t => coefficients (weight (1/64) 2) (z t) m) atTop) ∧
        TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator (by norm_num : (1/64:ℝ)<1/32) 1
          (lift (1/32) (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop := by
  obtain ⟨T₀,hT₀,hTP,v,hv,hρ,hcurves⟩ := WienerGalerkinUniformExistence.exists_uniform_curves
    ε hP hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hη hηR
  choose γ hγ₀ hγC hγ using hcurves
  let B := 2000*A*η^2
  have hB : 0≤B := by dsimp only [B]; positivity
  let T := min T₀ (1/(128*(B+1)))
  have hT : 0<T := lt_min hT₀ (by positivity)
  have hTT : T≤T₀ := min_le_left _ _
  have hBT : B*T≤1/64 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<128*(B+1))).mp (min_le_right T₀ (1/(128*(B+1))))
    have hn := mul_nonneg hB hT.le
    nlinarith only [hh,hn,hT]
  have ht₀ (t : ℝ) (ht : t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) T₀ := ⟨ht.1,ht.2.trans hTT⟩
  have hphys (t : ℝ) (ht : t∈Icc (0:ℝ) T) : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,(mul_le_mul_of_nonneg_left (ht₀ t ht).2 (sq_nonneg η)).trans hTP⟩
  have hlarge (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : ‖lift (1/16) N ((γ N t:State N).2:E)‖≤1/64 := by
    exact ((norm_lift_mono (hρ t (ht₀ t ht)).1 N _).trans (hγ N t (ht₀ t ht)).2.2.2).trans
      ((mul_le_mul_of_nonneg_left ht.2 hB).trans hBT)
  let G (N : ℕ) (t : ℝ) := lift (1/32) N ((γ N t:State N).2:E)
  let DG (N : ℕ) (t : ℝ) := stateOperator (1/32) N
    (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t))
  let L : ℝ≥0 := ⟨(513*|ε|+B)*WienerDerivativeGain.gainConstant (1/32) (1/16)*(1/64)+B,by
    have hg := (WienerDerivativeGain.gainConstant_pos (by norm_num : (1/32:ℝ)<1/16)).le
    positivity⟩
  have hd (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : HasDerivWithinAt (G N) (DG N t) (Icc 0 T) t :=
    (hasDerivAt_path (1/32) (hγ N t (ht₀ t ht)).1).hasDerivWithinAt
  have hL (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : ‖DG N t‖≤L := by
    have hp := hγ N t (ht₀ t ht)
    exact WienerGalerkinFixedRadiusRate.field_bound (by norm_num : (0:ℝ)≤1/32)
      (by norm_num : (1/32:ℝ)≤1/4) (by norm_num : (1/32:ℝ)<1/16)
      N (γ N t) η ε t V le_rfl (hlarge N t ht) hS (hDV _ (hphys t ht))
      (hdiv _ (hphys t ht)) (hcurl _ (hphys t ht)) hR hA0
      (hballs _ (ball_subset_closedBall (mem_ball_iff_norm.mpr hp.2.2.1)))
      (fun x hx => hA _ (hphys t ht) x ((hballs _ (ball_subset_closedBall
        (mem_ball_iff_norm.mpr hp.2.2.1))) (sphere_subset_closedBall hx))) hη hηR
  have h0 (N : ℕ) : ‖G N 0‖≤0 := by
    dsimp only [G]
    rw [hγ₀ N,diskState_shape,← operator_eq_lift,map_zero,norm_zero]
  obtain ⟨z,φ,hφ,_,_,hsum,hcoeff,hu⟩ := WienerTimeDerivativeGain.exists_uniformly_convergent_subsequence_gain
    (by norm_num : (1/64:ℝ)<1/32) 1 hT.le L G DG hd hL h0
  refine ⟨T,hT,(mul_le_mul_of_nonneg_left hTT (sq_nonneg η)).trans hTP,γ,?_,z,φ,hφ,hsum,?_,hu⟩
  · intro N
    refine ⟨hγ₀ N,(hγC N).mono (fun t ht => ?_),fun t ht => ?_⟩
    · constructor <;> linarith only [ht.1,(ht₀ t ht).2]
    · exact ⟨(hγ N t (ht₀ t ht)).1,(hγ N t (ht₀ t ht)).2.1,(hγ N t (ht₀ t ht)).2.2.1⟩
  · intro m
    have he (N : ℕ) (t : Time T) : coefficients (weight (1/32) 1) (G N t)=
        coefficients (weight 0 1) ((γ N t:State N).2:E) := by
      dsimp only [G]
      rw [coefficients_lift,← WienerFiniteHighBand.coefficients_projection 0 1 N
        ((γ N t:State N).2:E),projection_eq_of_range]
    simpa only [he] using hcoeff m

end EulerLean.Patch.WienerGalerkinShapeCompactness
