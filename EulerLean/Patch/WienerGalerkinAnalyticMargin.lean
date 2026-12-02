/-
A genuine stronger positive-radius margin on the SAME selected family
and limit, source PDF86. The actual closed finite ODE is used again on
one shorter prefix, with its positive time chosen BEFORE every cutoff.
The true first-contact estimate gives norm <=1/1024 at radius 1/64.
The contractive order-lowering map transfers it to the already selected
strong order-two limit. No new trajectories/subsequence, positive-radius
smallness, future norm bound or weighted-type identification is assumed.
-/
import EulerLean.Patch.WienerOrderRestriction

noncomputable section
namespace EulerLean.Patch.WienerGalerkinAnalyticMargin
open Set Filter Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerFiniteRadiusLift WienerGalerkinActualRhsLimit WienerTimeCompactness
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

def restricted {T τ : ℝ} (h : τ≤T) (z : Time T →ᵇ E) : Time τ →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => z ⟨t,t.property.1,t.property.2.trans h⟩,
    z.continuous.comp (continuous_subtype_val.subtype_mk (fun t => ⟨t.property.1,t.property.2.trans h⟩))⟩

theorem stronger_margin {T P : ℝ} (hT : 0<T) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {R A η : ℝ} (hR : 0<R) (hA0 : 0≤A) (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hzero : ∀ N,((γ N 0:State N).2:E)=0)
    (hγC : ∀ N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hball : ∀ N t,t∈Icc (0:ℝ) T → closedBall (γ N t:State N).1 R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (z : Time T →ᵇ E) (φ : ℕ → ℕ)
    (hu : TendstoUniformly (lifted (by norm_num : (1/64:ℝ)<1/32) γ φ) z atTop) :
    ∃ (τ : ℝ) (_hτ : 0<τ) (hτT : τ≤T),
      (∀ N t,t∈Icc (0:ℝ) τ → ‖lift (1/64) N ((γ N t:State N).2:E)‖≤1/1024) ∧
      ∀ t:Time τ,‖WienerOrderRestriction.operator (1/64) 1 (restricted hτT z t)‖≤1/1024 := by
  let B := 2000*A*η^2
  have hB : 0≤B := by dsimp only [B]; positivity
  let v := 1+768*|ε|+3000*A*η^2
  have hv : 0<v := by dsimp only [v]; positivity
  let τ := min T (min (1/(16*v)) (1/(1024*(B+1))))
  have hτ : 0<τ := lt_min hT (lt_min (by positivity) (by positivity))
  have hτT : τ≤T := min_le_left _ _
  have hvτ : v*τ≤1/16 := by
    have hh : τ≤1/(16*v) := (min_le_right T _).trans (min_le_left _ _)
    have hmul := (le_div_iff₀ (by positivity : 0<16*v)).mp hh
    nlinarith only [hmul]
  have hBτ : B*τ≤1/1024 := by
    have hh : τ≤1/(1024*(B+1)) := (min_le_right T _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : 0<1024*(B+1))).mp hh
    nlinarith only [hmul,hτ]
  have htime (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,
      (mul_le_mul_of_nonneg_left (ht.2.trans hτT) (sq_nonneg η)).trans hTP⟩
  have hρ (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : 1/16≤1/8-v*t ∧ 1/8-v*t≤1/8 := by
    have hh := mul_le_mul_of_nonneg_left ht.2 hv.le
    have hn := mul_nonneg hv.le ht.1
    constructor <;> linarith only [hh,hvτ,hn]
  have hfamily (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : ‖lift (1/64) N ((γ N t:State N).2:E)‖≤1/1024 := by
    have hsub : Icc (0:ℝ) τ⊆Icc (0:ℝ) T := Icc_subset_Icc le_rfl hτT
    have hg := WienerGalerkinClosedGrowth.actual_closed_growth ε N hτ.le ((hγC N).mono hsub)
      (fun t ht => hγ N t (hsub ht)) (hzero N) hS
      (fun t ht => hDV _ (htime t ht)) (fun t ht => hdiv _ (htime t ht)) (fun t ht => hcurl _ (htime t ht))
      hR hA0 hη hηR (fun t ht => hball N t (hsub ht))
      (fun t ht x hx => hA _ (htime t ht) x ((hball N t (hsub ht)) (sphere_subset_closedBall hx))) hv.le
      (fun t ht => ⟨(by norm_num : (0:ℝ)≤1/16).trans (hρ t ht).1,(hρ t ht).2.trans (by norm_num)⟩)
      (by dsimp only [v]; nlinarith) (by change B*τ≤1/128; linarith only [hBτ])
    have hm : (1/64:ℝ)≤1/8-v*t := (by norm_num : (1/64:ℝ)≤1/16).trans (hρ t ht).1
    exact ((WienerFiniteRadiusLinear.norm_lift_mono hm N _).trans (hg.2 t ht).1).trans
      ((mul_le_mul_of_nonneg_left ht.2 hB).trans hBτ)
  refine ⟨τ,hτ,hτT,hfamily,?_⟩
  intro t
  have hh := (WienerOrderRestriction.operator (1/64) 1).uniformContinuous.comp_tendstoUniformly hu
  have hp := (hh.tendsto_at (⟨t,t.property.1,t.property.2.trans hτT⟩:Time T)).norm
  apply le_of_tendsto hp
  filter_upwards [] with n
  change ‖WienerOrderRestriction.operator (1/64) 1 (WienerDerivativeGain.operator
    (by norm_num : (1/64:ℝ)<1/32) 1 (lift (1/32) (φ n) ((γ (φ n) t:State (φ n)).2:E)))‖≤1/1024
  rw [WienerOrderRestriction.gain_lift]
  exact hfamily (φ n) t t.property

end EulerLean.Patch.WienerGalerkinAnalyticMargin
