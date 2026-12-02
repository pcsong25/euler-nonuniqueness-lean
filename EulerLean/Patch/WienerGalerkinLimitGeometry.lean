/-
Actual REAL/high/small geometry of a common Galerkin shape limit.
The positive-radius second-order model is reweighted by a proved
contractive CLM to the radius-zero first-order chart. Physical coefficients
are preserved exactly; the weighted models are never identified. Genuine
uniform convergence then transfers coefficient reality, high-frequency
support, the chart norm bound and the true initial disk to the limit.
This is a limit-geometry ingredient, not a limit time derivative or PDE.
-/
import EulerLean.Patch.WienerGalerkinCommonCompactness

noncomputable section
namespace EulerLean.Patch.WienerGalerkinLimitGeometry
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerFiniteHighBand WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerTimeCompactness
open scoped Topology BoundedContinuousFunction
local notation "E" => Space ℤ

theorem weight_toBase_le {ρ : ℝ} (hρ : 0≤ρ) (m : ℤ) : weight 0 1 m≤weight ρ 2 m := by
  apply (WienerRadiusRestriction.weight_mono hρ 1 m).trans
  unfold weight
  simp only [pow_one,pow_two]
  have hx := abs_nonneg (m:ℝ)
  have he := (Real.exp_pos (ρ*|(m:ℝ)|)).le
  nlinarith only [mul_nonneg (mul_nonneg hx (by linarith : 0≤1+|(m:ℝ)|)) he]

def toBase {ρ : ℝ} (hρ : 0≤ρ) : E →L[ℂ] E :=
  WienerRadiusRestriction.operator (weight_pos 0 1) (weight_pos ρ 2) (weight_toBase_le hρ)

theorem physical_coefficients {ρ : ℝ} (hρ : 0≤ρ) (g : E) :
    coefficients (weight 0 1) (toBase hρ g)=coefficients (weight ρ 2) g :=
  WienerRadiusRestriction.coefficients_restrict (weight_pos 0 1) (weight_pos ρ 2) (weight_toBase_le hρ) g

theorem norm_toBase_le {ρ : ℝ} (hρ : 0≤ρ) (g : E) : ‖toBase hρ g‖≤‖g‖ :=
  WienerRadiusRestriction.norm_restrict_le (weight_pos 0 1) (weight_pos ρ 2) (weight_toBase_le hρ) g

theorem second_order_toBase {ρ : ℝ} (hρ : 0≤ρ) (g : E) :
    Summable (fun m => weight 0 2 m*‖coefficients (weight 0 1) (toBase hρ g) m‖) ∧
      wienerNorm 0 2 (coefficients (weight 0 1) (toBase hρ g))≤‖g‖ := by
  rw [physical_coefficients]
  have hs := summable_coefficients (weight_pos ρ 2) g
  have hp (m : ℤ) : weight 0 2 m*‖coefficients (weight ρ 2) g m‖≤
      weight ρ 2 m*‖coefficients (weight ρ 2) g m‖ :=
    mul_le_mul_of_nonneg_right (WienerRadiusRestriction.weight_mono hρ 2 m) (norm_nonneg _)
  have hl := hs.of_nonneg_of_le (fun m => mul_nonneg (weight_pos 0 2 m).le (norm_nonneg _)) hp
  exact ⟨hl,(Summable.tsum_le_tsum hp hl hs).trans_eq (norm_eq_wienerNorm ρ 2 g).symm⟩

theorem toBase_gain_lift {ρ σ : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (N : ℕ)
    (g : (projection N).toLinearMap.range) :
    toBase hρ (WienerDerivativeGain.operator hrs 1 (lift σ N (g:E)))=g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos 0 1)
  rw [physical_coefficients,WienerDerivativeGain.physical_coefficients_operator,coefficients_lift,
    ← coefficients_projection 0 1 N (g:E),projection_eq_of_range]

theorem uniform_base_convergence {ρ σ T : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ)
    (γ : (N : ℕ) → ℝ → states N) (φ : ℕ → ℕ) {z : Time T →ᵇ E}
    (hu : TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator hrs 1
      (lift σ (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop) :
    TendstoUniformly (fun n (t:Time T) => ((γ (φ n) t:State (φ n)).2:E))
      (fun t => toBase hρ (z t)) atTop := by
  have hh := (toBase hρ).uniformContinuous.comp_tendstoUniformly hu
  simpa only [Function.comp_def,toBase_gain_lift hρ hrs] using hh

theorem limit_geometry {ρ σ T : ℝ} (hρ : 0≤ρ) (hrs : ρ<σ) (hT : 0≤T)
    (γ : (N : ℕ) → ℝ → states N) (φ : ℕ → ℕ) (b : EulerLean.Plane)
    (hzero : ∀ N,γ N 0=WienerGalerkinDiskState.diskState N b)
    (hsmall : ∀ N t,t∈Icc (0:ℝ) T → ‖((γ N t:State N).2:E)‖≤1/64)
    {z : Time T →ᵇ E}
    (hu : TendstoUniformly (fun n (t:Time T) => WienerDerivativeGain.operator hrs 1
      (lift σ (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop) :
    Continuous (fun t:Time T => toBase hρ (z t)) ∧
      (∀ t,WienerReality.reality (toBase hρ (z t))=toBase hρ (z t) ∧
        low (toBase hρ (z t))=0 ∧ ‖toBase hρ (z t)‖≤1/64) ∧
      toBase hρ (z ⟨0,le_rfl,hT⟩)=0 := by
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
    have ht' : Tendsto (fun _ : ℕ => (0:E)) atTop (𝓝 (toBase hρ (z ⟨0,le_rfl,hT⟩))) := by
      simpa only [hzero,WienerGalerkinDiskState.diskState_shape] using ht
    exact tendsto_nhds_unique ht' tendsto_const_nhds

end EulerLean.Patch.WienerGalerkinLimitGeometry
