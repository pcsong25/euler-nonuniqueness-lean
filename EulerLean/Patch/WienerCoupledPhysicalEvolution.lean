/-
ONE source-only coupled coefficient and physical-patch construction,
sourcePDF82--87. ClosedNormalEvolution is invoked ONCE. Its SAME selected
g/c retain the true normal/center jets, actual reconstructed coefficient
ODE and exact physical unsigned/signed transport. The compact physical
stream is constructed AFTER those paths, via WienerNormalTransport,
without invoking a second coefficient or transport factory.

This preserves the witnesses needed when the physical patch is later
identified with the GIVEN original tag and its material-Jacobian budget
is applied. All coefficient jets, physical flows, transports, joint
measurability and genuine weighted centroid are conclusions; no hard
PDE, assigned forcing derivative, curve or reconstructed rate is input.
The initial disk, eta^2 clock and original physical V are retained.
This is LOCAL existence, not source-uniform analytic continuation or a
proportional same-disk comparison. Those remain separate obligations.
-/
import EulerLean.Patch.WienerNormalTransport
import EulerLean.Patch.WienerNormalCoefficientRecovery

noncomputable section
namespace EulerLean.Patch.WienerCoupledPhysicalEvolution
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ
local notation "ρ" => (1/256:ℝ)

theorem exists_local_evolution (ε:ℝ) {Ptime:ℝ} (hPtime:0<Ptime)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCover:Icc (0:ℝ) Ptime ×ˢ S ⊆ U)
    (hCurl:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) Ptime,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    ∃T>0,η^2*T≤Ptime ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c
        (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients (by norm_num:0≤ρ) (g t))) t) ∧
      (∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight (1/256) 1) (g s) m)
        (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight (1/256) 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients (by norm_num:0≤(1/256:ℝ)) ε (g t) m+
          WienerSourceNormalRate.forcing (by norm_num:0≤(1/256:ℝ)) η (V (η^2*t)) (c t) (g t) m else 0) t) ∧
      ∃Pe:ℝ×Plane→ℝ,∃N:Set (ℝ×Plane),
        ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N⊆U ∧
        (∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),(η^2*s,x)∈N) ∧
        EqOn (StreamTestDerivatives.streamTest Pe) (Function.uncurry V) N ∧
        let μ:=WienerPhysicalDensityFlow.density (by norm_num:0≤ρ) 1 η g c
        let ω:=WienerPhysicalDensityFlow.density (by norm_num:0≤ρ) ε η g c
        let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest Pe)
        let X:=IntervalContinuousFlow.forward (η^2*T) u
        let Y:=IntervalContinuousFlow.inverse (η^2*T) u
        Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
          Flow.ExactTransportOn (η^2*T) μ (fun x=>DiskDensity.density η (x-b)) X ∧
          Flow.ExactTransportOn (η^2*T) ω (fun x=>ε*DiskDensity.density η (x-b)) X ∧
          AEStronglyMeasurable (Function.uncurry μ)
            (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
          AEStronglyMeasurable (Function.uncurry ω)
            (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
          ∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
            (∫x:Plane,μ τ x • x)=c (τ/η^2) := by
  have hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) Ptime ×ˢ S):=
    hV.continuousOn.mono hCover
  have hDV:∀t∈Icc (0:ℝ) Ptime,DifferentiableOn ℝ (V t) S:=by
    intro t ht x hx
    have hAt:=hV.contDiffAt (hU.mem_nhds (hCover (show (t,x)∈Icc (0:ℝ) Ptime ×ˢ S from ⟨ht,hx⟩)))
    have hComp:=hAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (hComp.differentiableAt (by simp)).differentiableWithinAt
  have hDivS:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    intro t ht x hx
    simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv (t,x) (hCover ⟨ht,hx⟩)
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,_,hg0,hc0,hGood,hHD⟩:=
    WienerClosedNormalEvolution.exists_local_evolution ε hPtime hS hconv hVC hDV hDivS hCurl
      hr hR hA0 hBalls hA hη hηR
  have hρ:0<ρ:=by norm_num
  have hSmall (s:ℝ) (hs:s∈Icc (0:ℝ) T):‖g s‖<1/64:=
    (hGood s hs).2.2.1.trans_lt (by norm_num)
  have hTube:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (4*η),(η^2*s,x)∈U:=by
    intro s hs x hx
    have ht:η^2*s∈Icc (0:ℝ) Ptime:=
      ⟨mul_nonneg (sq_nonneg η) hs.1,(mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)).trans hTP⟩
    have hb:c s∈Metric.closedBall b r:=by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hGood s hs).2.2.2.2.le
    exact hCover ⟨ht,hBalls _ hb (Metric.closedBall_subset_closedBall (by linarith) hx)⟩
  have hCoef:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (CircularMultiplier.weight (1/256) 1) (g s) m)
      (if 2≤|(m:ℝ)| then CircularMultiplier.diagonal ε (coefficients (CircularMultiplier.weight (1/256) 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients (by norm_num:0≤(1/256:ℝ)) ε (g t) m+
        WienerSourceNormalRate.forcing (by norm_num:0≤(1/256:ℝ)) η (V (η^2*t)) (c t) (g t) m else 0) t:=by
    intro t ht
    have hgt:HasDerivAt g (deriv g t) t:=
      ((hgC1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hHigh:∀ᶠs in 𝓝 t,low (g s)=0:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hGood s (Ioo_subset_Icc_self hs)).2.1
    have hReal:∀ᶠs in 𝓝 t,WienerReality.reality (g s)=g s:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hGood s (Ioo_subset_Icc_self hs)).1
    have htime:η^2*t∈Icc (0:ℝ) Ptime:=
      ⟨mul_nonneg (sq_nonneg η) ht.1.le,(mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg η)).trans hTP⟩
    have hball:Metric.closedBall (c t) R⊆S:=hBalls _ (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hGood t (Ioo_subset_Icc_self ht)).2.2.2.2.le)
    exact WienerNormalCoefficientRecovery.coefficient_equation (by norm_num:0≤(1/256:ℝ)) (by norm_num) hgt
      ((hGood t (Ioo_subset_Icc_self ht)).2.2.1.trans_lt (by norm_num)) hHigh hReal
      (hGood t (Ioo_subset_Icc_self ht)).2.2.2.1 hS (hDV _ htime) (hDivS _ htime) (hCurl _ htime)
      hR hball (fun x hx=>hA _ htime _ (hball (Metric.sphere_subset_closedBall hx))) hη hηR ε
      (hHD t ht).2
  obtain ⟨Pe,N,hPe,hcPe,hN,hNU,hTN,hEq,hFlow,hμT,hωT,hμASM,hωASM,hFirst⟩:=
    WienerNormalTransport.exists_transport hρ hη hT ε hgC1 hg.continuousOn hc.continuousOn
      (fun s hs=>(hGood s hs).2.2.1) (fun s hs=>(hGood s hs).1)
      (fun s hs=>(hGood s hs).2.1) hU hV hDiv hTube
      (fun s hs=>(hHD s hs).1) (fun s hs=>(hHD s hs).2)
  have hμ0:WienerPhysicalDensityFlow.density hρ.le 1 η g c 0=fun x=>DiskDensity.density η (x-b):=by
    funext x
    simpa only [one_mul] using WienerPhysicalDensityFlow.initial_density hρ.le hη 1 hg0 hc0 x
  have hω0:WienerPhysicalDensityFlow.density hρ.le ε η g c 0=fun x=>ε*DiskDensity.density η (x-b):=by
    funext x
    exact WienerPhysicalDensityFlow.initial_density hρ.le hη ε hg0 hc0 x
  rw [hμ0] at hμT
  rw [hω0] at hωT
  exact ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,(fun s hs=>(hHD s hs).1),hCoef,
    Pe,N,hPe,hcPe,hN,hNU,hTN,hEq,hFlow,hμT,hωT,hμASM,hωASM,hFirst⟩

end EulerLean.Patch.WienerCoupledPhysicalEvolution
