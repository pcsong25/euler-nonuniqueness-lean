/-
Nonzero initial-value geometry of a genuine common Galerkin limit.
Every weighted model retains its own physical coefficients. Actual high
projections converge at the strictly smaller radius zero, and the common
uniform limit therefore starts at the original high graph restricted from
its AVAILABLE initial radius. No disk initial value, larger analytic
radius, initial limit identity or nonlinear limit equation is assumed.
The reality, high support and chart norm follow from the actual finite
states before the initial identity is recovered by uniqueness of limits.
-/
import EulerLean.Patch.WienerGalerkinLimitGeometry
import EulerLean.Patch.WienerGalerkinInitialProjection

noncomputable section
namespace EulerLean.Patch.WienerGalerkinInitialLimitGeometry
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerFiniteHighBand WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerTimeCompactness
open WienerGalerkinLimitGeometry
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem limit_geometry {ρ σ κ T : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (hT : 0≤T) (hκ : 0<κ)
    (g₀ : E) (hReal : WienerReality.reality g₀=g₀) (hHigh : low g₀=0)
    (γ : (N : ℕ) → ℝ → states N) (φ : ℕ → ℕ) (hφ : StrictMono φ) (b : EulerLean.Plane)
    (hinit : ∀ N,γ N 0=WienerGalerkinInitialCurve.initialState N b
      (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)
      (WienerChartRadiusCompatibility.preserves_reality hκ.le g₀ hReal))
    (hsmall : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64)
    {z : Time T →ᵇ E}
    (hu : TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator hrs 1
      (lift σ (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop) :
    Continuous (fun t:Time T => toBase hρ (z t)) ∧
      (∀ t,WienerReality.reality (toBase hρ (z t))=toBase hρ (z t) ∧
        low (toBase hρ (z t))=0 ∧ ‖toBase hρ (z t)‖≤1/64) ∧
      toBase hρ (z ⟨0,le_rfl,hT⟩)=
        WienerRadiusRestriction.radiusOperator hκ.le 1 g₀ := by
  have hb := uniform_base_convergence hρ hrs γ φ hu
  refine ⟨(toBase hρ).continuous.comp z.continuous,?_,?_⟩
  · intro t
    have ht := hb.tendsto_at t
    have hr := WienerReality.operator.continuous.tendsto (toBase hρ (z t)) |>.comp ht
    change Tendsto (fun n : ℕ => WienerReality.reality ((γ (φ n) t:State (φ n)).2:E)) atTop
      (𝓝 (WienerReality.reality (toBase hρ (z t)))) at hr
    have he (n : ℕ) : WienerReality.reality ((γ (φ n) t:State (φ n)).2:E)=
        ((γ (φ n) t:State (φ n)).2:E) := (mem_states_iff _ _).mp (γ (φ n) t).property
    have hreal : WienerReality.reality (toBase hρ (z t))=toBase hρ (z t) := by
      have hr' : Tendsto (fun n : ℕ => ((γ (φ n) t:State (φ n)).2:E)) atTop
          (𝓝 (WienerReality.reality (toBase hρ (z t)))) := by
        simpa only [Function.comp_def,he] using hr
      exact tendsto_nhds_unique hr' ht
    have hl := low.continuous.tendsto (toBase hρ (z t)) |>.comp ht
    have hel (n : ℕ) : low ((γ (φ n) t:State (φ n)).2:E)=0 := by
      rw [← projection_eq_of_range (φ n) (γ (φ n) t:State (φ n)).2]
      exact projection_low _ _
    have hlow : low (toBase hρ (z t))=0 := by
      have hl' : Tendsto (fun _ : ℕ => (0:E)) atTop (𝓝 (low (toBase hρ (z t)))) := by
        simpa only [Function.comp_def,hel] using hl
      exact tendsto_nhds_unique hl' tendsto_const_nhds
    exact ⟨hreal,hlow,le_of_tendsto ht.norm (Eventually.of_forall (fun n => hsmall (φ n) t t.property))⟩
  · have ht := hb.tendsto_at (⟨0,le_rfl,hT⟩:Time T)
    have hi := (WienerGalerkinInitialProjection.projected_restriction_tendsto hκ g₀ hHigh).comp
      hφ.tendsto_atTop
    have ht' : Tendsto (fun n : ℕ => projection (φ n)
        (WienerRadiusRestriction.radiusOperator hκ.le 1 g₀)) atTop
        (𝓝 (toBase hρ (z ⟨0,le_rfl,hT⟩))) := by
      simpa only [hinit,WienerGalerkinInitialCurve.initialState] using ht
    exact tendsto_nhds_unique ht' hi


end EulerLean.Patch.WienerGalerkinInitialLimitGeometry
