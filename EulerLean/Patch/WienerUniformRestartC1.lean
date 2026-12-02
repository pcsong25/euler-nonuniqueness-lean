import EulerLean.Patch.WienerMovingCoefficientLimit
import EulerLean.Patch.WienerExplicitNearRecovery
import EulerLean.Patch.WienerUniformRestartCommon
import EulerLean.Patch.WienerNestedBanachDynamics
import EulerLean.Patch.WienerLocalC1Evolution

/-!
# Near-initial C1 contours on a literal uniform restart horizon

A genuine finite producer and common limit are retained at an explicit
horizon. Near-radius recovery has a second explicit prefix depending on
strip gaps and forcing only. The time and slope therefore precede every
small initial graph. The same limiting centroid stays in the closed
finite confinement region by actual uniform convergence.
-/

noncomputable section
namespace EulerLean.Patch.WienerUniformRestartC1
open Set Filter Metric Euler CircularMultiplier WeightedWienerSpace WienerProjections
open WienerCoupledGalerkin WienerRealGalerkinState WienerGalerkinLimitGeometry WienerTimeCompactness
open WienerGalerkinActualRhsLimit WienerGalerkinTimeDynamics WienerRadiusRestriction WienerLocalC1Evolution
open scoped Topology BoundedContinuousFunction ContDiff
local notation "E"=>Space ℤ

def horizon (ε κ ρ P r A η U eStop:ℝ):ℝ:=
  WienerExplicitNearRecovery.horizon κ ((ρ+κ)/2)
    (WienerUniformRestartHorizon.slowHorizon ε κ P r A η U eStop)
    (WienerUniformRestartHorizon.slowSpeed ε A η eStop) (2000*A*η^2)

theorem exists_local_evolution (ε : ℝ) {ρ κ:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hκq:κ≤1/4)
    (g₀:E) (hReal:WienerReality.reality g₀=g₀) (hHigh:low g₀=0) {P : ℝ} (hP : 0<P)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc 0 P ×ˢ S))
    (hDV : ∀ t∈Icc 0 P,DifferentiableOn ℝ (V t) S)
    (hdiv : ∀ t∈Icc 0 P,∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl : ∀ t∈Icc 0 P,∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b : Plane} {r R A η U eStop : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hballs : ∀ c∈closedBall b r,closedBall c R⊆S)
    (hA : ∀ t∈Icc 0 P,∀ x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hU0:0≤U) (hU:∀t∈Icc 0 P,∀c∈closedBall b r,‖V t c‖≤U)
    (hη : 0<η) (hηR : η≤R/4)
    (hStop0:0<eStop) (hStopCap:eStop≤min (r/8) (1/1024:ℝ))
    (hInitialSmall:‖g₀‖≤eStop/8) :
    ∃ (T : ℝ) (hT : 0<T),T=horizon ε κ ρ P r A η U eStop ∧ η^2*T≤P ∧
      ∃v>0,v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop ∧
      (∀t∈Icc (0:ℝ) T,κ/2≤κ-v*t ∧ κ-v*t≤κ) ∧
      ∃(θ:ℝ) (hrt:ρ<θ) (htk:θ<κ),∃ z : Time T →ᵇ E,∃ c : Time T →ᵇ Plane,∃ Q : Time T → E, Continuous Q ∧
      let g (t : Time T) := WienerOrderRestriction.operator θ 1 (z t)
      Continuous g ∧
      ContDiffOn ℝ 1 (extension hT.le (fun s:Time T =>
        radiusOperator hrt.le 1 (g s))) (Ioo (0:ℝ) T) ∧
      ContDiffOn ℝ 1 (fun t => WienerChartProfileConvergence.radialState hρ.le
        (extension hT.le (fun s:Time T => radiusOperator hrt.le 1 (g s)) t))
        (Ioo (0:ℝ) T) ∧ g ⟨0,le_rfl,hT.le⟩=
        radiusOperator htk.le 1 g₀ ∧ c ⟨0,le_rfl,hT.le⟩=b ∧
      (∀t:Time T,‖c t-b‖≤r) ∧
      (∀ t,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => weight θ 2 m*‖coefficients (weight θ 1) (g t) m‖) ∧
        WienerAreaChartGeometry.radialCoefficients (by norm_num : (0:ℝ)≤0) (toBase (hρ.trans hrt).le (z t))=
          WienerAreaChartGeometry.radialCoefficients (hρ.trans hrt).le (g t)) ∧
      (∀ t:Time T,Summable (fun m=>weight (κ-v*t) 1 m*‖coefficients (weight θ 1) (g t) m‖) ∧
        wienerNorm (κ-v*t) 1 (coefficients (weight θ 1) (g t))≤
          min (‖g₀‖+2000*A*η^2*t) eStop) ∧
      (∀ t,coefficients (weight ρ 1) (Q t)=fun m =>
        modeField (hρ.trans hrt).le η ε V z c m t) ∧
      ∀ t (ht : t∈Ioo (0:ℝ) T),
        HasDerivAt (extension hT.le (fun s:Time T =>
          radiusOperator hrt.le 1 (g s))) (Q ⟨t,Ioo_subset_Icc_self ht⟩) t ∧
        HasDerivAt (extension hT.le (c:Time T → Plane))
          (centerField (hρ.trans hrt).le η V z c ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  have hκ:0<κ:=hρ.trans hrk
  let T:=WienerUniformRestartHorizon.slowHorizon ε κ P r A η U eStop
  let v:=WienerUniformRestartHorizon.slowSpeed ε A η eStop
  obtain ⟨hT,hTP,hv,hStrip,γ,hγ,zRef,c,φ,hφ,_,hcoeff,_,hRest⟩ :=
    WienerUniformRestartCommon.exists_common_subsequence ε hκ hκq g₀ hReal hHigh hP
      hS hconv hV hDV hdiv hcurl hr hR hA0 hballs hA hU0 hU hη hηR hStop0 hStopCap hInitialSmall
  have hSpeed:v=(3/2:ℝ)*(32768*|ε| *eStop+2000*A*η^2)+eStop:=rfl
  have hc:=hRest.1
  have hcRef0:=hRest.2.2.2.2.1
  have hcBound:=hRest.2.2.2.2.2
  have hinit (N:ℕ):= (hγ N).1
  let B:=2000*A*η^2
  have hB:0≤B:=by dsimp only [B];positivity
  have hInitial:‖g₀‖≤1/2048:=hInitialSmall.trans (by
    have hh:=hStopCap.trans (min_le_right (r/8) (1/1024:ℝ));linarith)
  let θ:ℝ:=(ρ+κ)/2
  have hrt:ρ<θ:=by dsimp only [θ];linarith
  have htk:θ<κ:=by dsimp only [θ];linarith
  let τ:=WienerExplicitNearRecovery.horizon κ θ T v B
  obtain ⟨hτ,hτT,σ,hts,hsk,hm,zNew,hzC,hz,huτ⟩:=WienerExplicitNearRecovery.recover
    htk hT hv hB hInitial γ (fun N=>(hγ N).2.1)
    (fun N t ht=>(hγ N).2.2 t ht |>.2.2.2.1) φ hcoeff
  let ι:C(Time τ,Time T):=⟨fun t=>⟨t,t.property.1,t.property.2.trans hτT⟩,
    continuous_subtype_val.subtype_mk (fun t=>⟨t.property.1,t.property.2.trans hτT⟩)⟩
  let zτ:Time τ→ᵇ E:=BoundedContinuousFunction.mkOfCompact ⟨zNew,hzC⟩
  let cτ:=c.compContinuous ι
  have hsub:Icc (0:ℝ) τ⊆Icc (0:ℝ) T:=Icc_subset_Icc le_rfl hτT
  have hτP:η^2*τ≤P:=(mul_le_mul_of_nonneg_left hτT (sq_nonneg η)).trans hTP
  have hcτ:TendstoUniformly (fun n (t:Time τ)=>(γ (φ n) t:State (φ n)).1) cτ atTop:=hc.comp ι
  have hdτ (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) τ):
      ‖((γ N t:State N).2:E)‖≤1/64 ∧ ‖(γ N t:State N).1-b‖≤r:=
    ⟨((hγ N).2.2 t (hsub ht)).2.1.le.trans (hStopCap.trans
      ((min_le_right _ _).trans (by norm_num))),((hγ N).2.2 t (hsub ht)).2.2.1.le⟩
  have hjτ (N:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) τ):=((hγ N).2.2 t (hsub ht)).1
  obtain ⟨Q,hQc,hQ,hD⟩:=WienerNestedBanachDynamics.actual_c1_derivative hρ hrt hts
    (hsk.le.trans hκq) hκ hτ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hτP
    γ hinit hdτ (fun N=>((hγ N).2.1).mono hsub) hjτ hm zτ cτ φ hφ huτ hcτ
  let G (s:Time τ):=WienerOrderRestriction.operator θ 1 (zτ s)
  let F (s:Time τ):=radiusOperator hrt.le 1 (G s)
  have hfC:ContDiffOn ℝ 1 (extension hτ.le F) (Ioo (0:ℝ) τ):=contDiffOn_path hτ.le hQc hD
  have hlim (t:Time τ):‖G t‖≤1/1024:=(hz t).2.1
  have hsmall (t:ℝ) (ht:t∈Ioo (0:ℝ) τ):‖extension hτ.le F t‖<1/64:=by
    rw [extension_eq hτ.le F (Ioo_subset_Icc_self ht)]
    exact ((WienerChartRadiusCompatibility.norm_radius_le hrt.le _).trans
      (hlim ⟨t,Ioo_subset_Icc_self ht⟩)).trans_lt (by norm_num)
  have hout:ContDiffOn ℝ 1 (WienerChartProfileConvergence.radialState hρ.le)
      (ball (0:E) (1/64)):=by
    intro a ha
    exact (((WienerAreaChartAnalytic.contDiffAt_radialState hρ.le a
      (mem_ball_zero_iff.mp ha)).restrict_scalars ℝ).of_le (by simp)).contDiffWithinAt
  have hRadialC:=hout.comp hfC (fun t ht=>mem_ball_zero_iff.mpr (hsmall t ht))
  have hG:=WienerGalerkinInitialLimitGeometry.limit_geometry (hρ.trans hrt).le hts
    hτ.le hκ g₀ hReal hHigh γ φ hφ b hinit (fun N t ht=>(hdτ N t ht).1) (z:=zτ) huτ
  have hCenter:=WienerGalerkinInitialTimeDynamics.actual_limit_derivatives (hρ.trans hrt).le hts
    hτ.le hκ g₀ hReal hHigh ε hS hconv hDV hdiv hcurl hR hA0 hballs hA hη hηR hτP
    γ hinit hdτ hjτ zτ cτ φ hφ huτ hcτ
  have hg0:G ⟨0,le_rfl,hτ.le⟩=radiusOperator htk.le 1 g₀:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos θ 1)
    rw [WienerOrderRestriction.physical_coefficients,physical_coefficients_radiusOperator]
    have hh:=congrArg (coefficients (weight 0 1)) hG.2.2
    simpa only [WienerGalerkinLimitGeometry.physical_coefficients,physical_coefficients_radiusOperator] using hh
  have hc0:cτ ⟨0,le_rfl,hτ.le⟩=b:=hcRef0
  have hMovingRef:=WienerMovingCoefficientLimit.moving_bound γ φ hcoeff
    (fun N t ht=>(hγ N).2.2 t ht |>.2.2.2.1)
    (fun N t ht=>((hγ N).2.2 t ht |>.2.2.2.2).le)
  have hMoving (t:Time τ):Summable (fun m=>weight (κ-v*t) 1 m*
      ‖coefficients (weight θ 1) (G t) m‖) ∧
      wienerNorm (κ-v*t) 1 (coefficients (weight θ 1) (G t))≤
        min (‖g₀‖+2000*A*η^2*t) eStop:=by
    have he:coefficients (weight θ 1) (G t)=
        coefficients (weight (κ/8) 2) (zRef (ι t)):=by
      rw [WienerOrderRestriction.physical_coefficients]
      exact (hz t).1
    rw [he]
    exact hMovingRef (ι t)
  refine ⟨τ,hτ,rfl,hτP,v,hv,hSpeed,(fun t ht=>hStrip t (hsub ht)),θ,hrt,htk,zτ,cτ,Q,hQc,(WienerOrderRestriction.operator θ 1).continuous.comp zτ.continuous,
    hfC,hRadialC,hg0,hc0,(fun t=>hcBound (ι t)),?_,hMoving,hQ,fun t ht=>⟨hD t ht,(hCenter t ht).2⟩⟩
  intro t
  have hp:=WienerPositiveRadiusGeometry.order_geometry (hρ.trans hrt).le (zτ t)
    (hG.2.1 t).1 (hG.2.1 t).2.1
  exact ⟨hp.1,hp.2,hlim t,(WienerPositiveRadiusGeometry.order_second_order θ (zτ t)).1,
    WienerPositiveRadiusGeometry.same_radial_coefficients (hρ.trans hrt).le (zτ t)
      ((hlim t).trans (by norm_num))⟩


end EulerLean.Patch.WienerUniformRestartC1
