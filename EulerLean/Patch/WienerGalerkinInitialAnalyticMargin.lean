/-
A true nonzero-initial analytic margin on the SAME finite family and
already selected strong limit, source PDF86--87. Only an available
initial radius kappa and genuine small initial weighted norms are used.
For ANY target rho<=kappa/2, the actual original closed ODE and true
nonzero growth prove the margin on ONE positive prefix before ALL
cutoffs. Contractive order lowering transfers it to the SAME limit.
No disk start, larger analytic strip, future bound, new curve/subsequence,
material derivative along approximants or limit time jet is assumed.
-/
import EulerLean.Patch.WienerGalerkinAnalyticMargin
import EulerLean.Patch.WienerGalerkinInitialGrowth

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialAnalyticMargin
open Set Filter Metric Euler WeightedWienerSpace WienerCoupledGalerkin WienerRealGalerkinState
open WienerFiniteRadiusLift WienerGalerkinActualRhsLimit WienerTimeCompactness
open WienerGalerkinAnalyticMargin
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem stronger_margin {κ ρ σ T P : ℝ} (hκ:0<κ) (hκq:κ≤1/4)
    (hρκ:ρ≤κ/2) (hrs:ρ<σ) (hT : 0<T) (ε : ℝ)
    {S : Set Plane} (hS : IsOpen S) {V : ℝ → Plane → Plane}
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {R A η : ℝ} (hR : 0<R) (hA0 : 0≤A) (hη : 0<η) (hηR : η≤R/4) (hTP : η^2*T≤P)
    (γ : (N : ℕ) → ℝ → states N)
    (hInitial : ∀ N,‖lift κ N ((γ N 0:State N).2:E)‖≤1/2048)
    (hγC : ∀ N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hγ : ∀ N t,t∈Icc (0:ℝ) T → HasDerivAt (γ N)
      (realField (by norm_num : (0:ℝ)≤0) η ε V N t (γ N t)) t)
    (hball : ∀ N t,t∈Icc (0:ℝ) T → closedBall (γ N t:State N).1 R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (z : Time T →ᵇ E) (φ : ℕ → ℕ)
    (hu : TendstoUniformly (lifted hrs γ φ) z atTop) :
    ∃ (τ : ℝ) (_hτ : 0<τ) (hτT : τ≤T),
      (∀ N t,t∈Icc (0:ℝ) τ → ‖lift ρ N ((γ N t:State N).2:E)‖≤1/1024) ∧
      ∀ t:Time τ,‖WienerOrderRestriction.operator ρ 1 (restricted hτT z t)‖≤1/1024 := by
  let B := 2000*A*η^2
  have hB : 0≤B := by dsimp only [B]; positivity
  let v := 1+768*|ε|+3000*A*η^2
  have hv : 0<v := by dsimp only [v]; positivity
  let τ := min T (min ((κ/2)/v) (1/(2048*(B+1))))
  have hτ : 0<τ := lt_min hT (lt_min (by positivity) (by positivity))
  have hτT : τ≤T := min_le_left _ _
  have hvτ : v*τ≤κ/2 := by
    have hh : τ≤(κ/2)/v := (min_le_right T _).trans (min_le_left _ _)
    have hmul := (le_div_iff₀ hv).mp hh
    nlinarith only [hmul]
  have hBτ : B*τ≤1/2048 := by
    have hh : τ≤1/(2048*(B+1)) := (min_le_right T _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : 0<2048*(B+1))).mp hh
    nlinarith only [hmul,hτ]
  have htime (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : η^2*t∈Icc (0:ℝ) P :=
    ⟨mul_nonneg (sq_nonneg η) ht.1,
      (mul_le_mul_of_nonneg_left (ht.2.trans hτT) (sq_nonneg η)).trans hTP⟩
  have hladder (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : κ/2≤κ-v*t ∧ κ-v*t≤κ := by
    have hh := mul_le_mul_of_nonneg_left ht.2 hv.le
    have hn := mul_nonneg hv.le ht.1
    constructor <;> linarith only [hh,hvτ,hn]
  have hfamily (N : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) τ) : ‖lift ρ N ((γ N t:State N).2:E)‖≤1/1024 := by
    have hsub : Icc (0:ℝ) τ⊆Icc (0:ℝ) T := Icc_subset_Icc le_rfl hτT
    have hg := WienerGalerkinInitialGrowth.actual_closed_growth ε N hτ.le ((hγC N).mono hsub)
      (fun t ht => hγ N t (hsub ht)) hS
      (fun t ht => hDV _ (htime t ht)) (fun t ht => hdiv _ (htime t ht)) (fun t ht => hcurl _ (htime t ht))
      hR hA0 hη hηR (fun t ht => hball N t (hsub ht))
      (fun t ht x hx => hA _ (htime t ht) x ((hball N t (hsub ht)) (sphere_subset_closedBall hx))) hv.le
      (fun t ht => ⟨(half_pos hκ).le.trans (hladder t ht).1,(hladder t ht).2.trans hκq⟩)
      (by dsimp only [v]; nlinarith) (by
        have hi:=hInitial N
        change ‖lift κ N ((γ N 0:State N).2:E)‖+B*τ≤1/128
        linarith only [hi,hBτ])
    have hm : ρ≤κ-v*t := hρκ.trans (hladder t ht).1
    have hh:=(WienerFiniteRadiusLinear.norm_lift_mono hm N _).trans (hg.2 t ht).1
    have hb:=(mul_le_mul_of_nonneg_left ht.2 hB).trans hBτ
    have hi:=hInitial N
    change B*t≤1/2048 at hb
    linarith only [hh,hi,hb]
  refine ⟨τ,hτ,hτT,hfamily,?_⟩
  intro t
  have hh := (WienerOrderRestriction.operator ρ 1).uniformContinuous.comp_tendstoUniformly hu
  have hp := (hh.tendsto_at (⟨t,t.property.1,t.property.2.trans hτT⟩:Time T)).norm
  apply le_of_tendsto hp
  filter_upwards [] with n
  change ‖WienerOrderRestriction.operator ρ 1 (WienerDerivativeGain.operator
    hrs 1 (lift σ (φ n) ((γ (φ n) t:State (φ n)).2:E)))‖≤1/1024
  rw [WienerOrderRestriction.gain_lift]
  exact hfamily (φ n) t t.property


end EulerLean.Patch.WienerGalerkinInitialAnalyticMargin
