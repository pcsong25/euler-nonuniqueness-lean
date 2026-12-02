import EulerLean.Patch.WienerNearRadiusRecovery
import EulerLean.Patch.WienerFiniteRadiusLinear
import EulerLean.Patch.WienerTimeCompactness

/-!
# Recovery on an explicit prefix

The near-initial-strip recovery has a literal prefix determined by the
available and requested radii, finite horizon, slope and forcing bound.
It is independent of the initial graph, finite curves and subsequence.
All summability and strong convergence are derived from the actual
moving finite-family bounds, not from a reverse radius restriction.
-/

noncomputable section
namespace EulerLean.Patch.WienerExplicitNearRecovery
open Set Filter Euler CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open WienerCoupledGalerkin WienerRealGalerkinState WienerFiniteRadiusLift WienerFiniteRadiusLinear WienerTimeCompactness
open scoped Topology
local notation "E"=>Space ℤ

def horizon (κ ρ T v B:ℝ):ℝ:=
  min T (min ((κ-(κ+ρ)/2)/v) (1/(2048*(B+1))))

/-- Actual near-radius recovery at exactly the stated graph-independent prefix. -/
theorem recover {κ ρ T v B M:ℝ} (hrk:ρ<κ) (hT:0<T) (hv:0<v)
    (hB:0≤B) (hM:M≤1/2048) (γ:(N:ℕ)→ℝ→states N)
    (hC:∀N,ContDiffOn ℝ 1 (γ N) (Icc (0:ℝ) T))
    (hMoving:∀N t,t∈Icc (0:ℝ) T→‖lift (κ-v*t) N ((γ N t:State N).2:E)‖≤M+B*t)
    (φ:ℕ→ℕ) {f:Time T→ℤ→ℂ}
    (hf:∀m,TendstoUniformly (fun n (t:Time T)=>coefficients (weight 0 1)
      ((γ (φ n) t:State (φ n)).2:E) m) (fun t=>f t m) atTop):
    let τ:=horizon κ ρ T v B
    0<τ ∧ ∃(hτT:τ≤T),∃(σ₁:ℝ) (hrl:ρ<σ₁),σ₁<κ ∧
      (∀N t,t∈Icc (0:ℝ) τ→‖lift σ₁ N ((γ N t:State N).2:E)‖≤1/1024) ∧
      ∃z:Time τ→E,Continuous z ∧
        (∀t,coefficients (weight ρ 2) (z t)=f ⟨t,t.property.1,t.property.2.trans hτT⟩ ∧
          ‖WienerOrderRestriction.operator ρ 1 (z t)‖≤1/1024 ∧
          Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 2) (z t) m‖)) ∧
        TendstoUniformly (fun n (t:Time τ)=>WienerDerivativeGain.operator
          hrl 1 (lift σ₁ (φ n) ((γ (φ n) t:State (φ n)).2:E))) z atTop := by
  let σ₁:ℝ:=(κ+ρ)/2
  have hrl:ρ<σ₁:=by dsimp only [σ₁];linarith
  have hlk:σ₁<κ:=by dsimp only [σ₁];linarith
  let τ:=horizon κ ρ T v B
  have hτ:0<τ:=lt_min hT (lt_min (by positivity) (by positivity))
  have hτT:τ≤T:=min_le_left _ _
  have hvτ:v*τ≤κ-σ₁:=by
    have hh:τ≤(κ-σ₁)/v:=(min_le_right T _).trans (min_le_left _ _)
    have hh':=(le_div_iff₀ hv).mp hh
    nlinarith only [hh']
  have hBτ:B*τ≤1/2048:=by
    have hh:τ≤1/(2048*(B+1)):=(min_le_right T _).trans (min_le_right _ _)
    have hh':=(le_div_iff₀ (by positivity : 0<2048*(B+1))).mp hh
    nlinarith only [hh',hτ]
  have hsub:Icc (0:ℝ) τ⊆Icc (0:ℝ) T:=Icc_subset_Icc le_rfl hτT
  have hFinite (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) τ):‖lift σ₁ N ((γ N t:State N).2:E)‖≤1/1024:=by
    have hvt: v*t≤κ-σ₁:=(mul_le_mul_of_nonneg_left ht.2 hv.le).trans hvτ
    have hh:=(norm_lift_mono (by linarith : σ₁≤κ-v*t) N _).trans (hMoving N t (hsub ht))
    have hb:=(mul_le_mul_of_nonneg_left ht.2 hB).trans hBτ
    linarith only [hh,hb,hM]
  let F:ℕ→Time τ→E:=fun n t=>lift σ₁ (φ n) ((γ (φ n) t:State (φ n)).2:E)
  have hFC (n:ℕ):Continuous (F n):=
    (contDiffOn_path σ₁ ((hC (φ n)).mono hsub)).continuousOn.domRestrict
  let ι:Time τ→Time T:=fun t=>⟨t,t.property.1,t.property.2.trans hτT⟩
  have hcoeff (m:ℤ):TendstoUniformly (fun n t=>coefficients (weight σ₁ 1) (F n t) m)
      (fun t=>f (ι t) m) atTop:=by
    have he (n:ℕ) (t:Time τ):coefficients (weight σ₁ 1) (F n t)=
        coefficients (weight 0 1) ((γ (φ n) t:State (φ n)).2:E):=by
      dsimp only [F]
      rw [coefficients_lift,←WienerFiniteHighBand.coefficients_projection 0 1 (φ n)
        ((γ (φ n) t:State (φ n)).2:E),projection_eq_of_range]
    simpa only [he,Function.comp_def,ι] using (hf m).comp ι
  obtain ⟨H,hH,hGcont,hGlim⟩:=WienerNearRadiusRecovery.continuous_recovery hrl 1 F hFC
    (fun n t=>hFinite (φ n) t t.property) hcoeff
  let θ:ℝ:=(ρ+σ₁)/2
  have hrt:ρ<θ:=by dsimp only [θ];linarith
  have htl:θ<σ₁:=by dsimp only [θ];linarith
  obtain ⟨z,hzC,hz,hlim⟩:=WienerNearRadiusRecovery.second_order_recovery hrt htl F hFC
    (fun n t=>hFinite (φ n) t t.property) hcoeff
  have hEq (t:Time τ):WienerOrderRestriction.operator ρ 1 (z t)=radiusOperator hrl.le 1 (H t):=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    rw [WienerOrderRestriction.physical_coefficients,(hz t).1,physical_coefficients_radiusOperator,(hH t).1]
  refine ⟨hτ,hτT,σ₁,hrl,hlk,hFinite,z,hzC,?_,?_⟩
  · intro t
    refine ⟨(hz t).1,?_,summable_coefficients (weight_pos ρ 2) (z t)⟩
    rw [hEq]
    exact (WienerChartRadiusCompatibility.norm_radius_le hrl.le (H t)).trans (hH t).2
  · exact hlim

end EulerLean.Patch.WienerExplicitNearRecovery
