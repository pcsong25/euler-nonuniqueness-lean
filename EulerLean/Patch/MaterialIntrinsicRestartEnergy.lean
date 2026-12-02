/-
Actual stopped source energy in ONE intrinsic GLOBAL coefficient clock,
source PDF87. A local provided material path refers to the SAME original
physical tag and exterior. Its representation identifies the complete
positive corrected array with the original intrinsic correction before
any weighted sum; thus restarting does not reset Q(0) by a raw graph plus
forcing triangle bound. Genuine dissipation integrability is transferred
by the primary interval-translation theorem before the literal translated
integrals are compared. The global paper radius is retained exactly.
This is an actual-source stopped-interval adapter, not global existence
or removal of the explicit STOP condition.
-/
import EulerLean.Patch.MaterialRestartStoppedEnergy
import EulerLean.Patch.MaterialMovingInitialContinuity
import EulerLean.Patch.WienerIntrinsicProfile

noncomputable section
namespace EulerLean.Patch.MaterialIntrinsicRestartEnergy
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {t₀:ℝ} {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ}
variable {Vₗ:ℝ→Plane→Plane} {μₗ:ℝ→Plane→ℝ}
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane}
variable (hg:ContinuousOn g (Icc 0 T)) (hgD:ContDiffOn ℝ 1 g (Ioo 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable (hg2:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) (hcPe:HasCompactSupport Pe)
variable (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
  StreamTestDerivatives.streamTest Pe (η^2*s,x)=Vₗ (η^2*s) x)
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (Vₗ (η^2*s)) (c s)
  (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s)
variable (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μₗ τ x • x) volume ∧
  MaterialDiskForcingTime.firstMoment μₗ τ=c (τ/η^2))
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry Vₗ) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (Vₗ p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (Vₗ p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μₗ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (Vₗ τ) (MaterialDiskForcingTime.firstMoment μₗ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry Vₗ) (deriv (MaterialDiskForcingTime.firstMoment μₗ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μₗ τ+z)‖≤M)
variable (hODE:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
    WienerSourceNormalRate.forcing hρ.le η (Vₗ (η^2*s)) (c s) (g s) m else 0) s)
include hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2 hPe hcPe he hCD hMoment
include hA0 hU hV hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_energy {κ κGlobal vloc B K Λ:ℝ} (hκ:κ≤1/4) (hvloc:0≤vloc)
    (hSpeed:vloc<Λ*η^2) (hK:0≤K)
    (hShiftV:Vₗ=fun τ=>V (t₀+τ)) (hShiftμ:μₗ=fun τ=>μ (t₀+τ))
    (hOrigin:κ=κGlobal-(Λ*η^2)*(t₀/η^2))
    (hRep:∀s∈Icc (0:ℝ) T,WienerIntrinsicProfile.Represents η (μ (t₀+η^2*s)) ρ (c s) (g s))
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-vloc*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawCap:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1 (coefficients (weight ρ 1) (g s))≤1/1024)
    (hGrowth:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s)
    (hStop:∀s∈Icc (0:ℝ) T,wienerNorm (κGlobal-(Λ*η^2)*(t₀/η^2+s)) 1
      (WienerIntrinsicProfile.corrected η ε V μ (t₀/η^2+s))≤K*η^2)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hrange:∀s∈Icc (0:ℝ) T,0≤κ-(Λ*η^2)*s ∧ρ≤κ-vloc*s):
    let a:=t₀/η^2
    let Q:ℝ→ℝ:=fun s=>wienerNorm (κGlobal-(Λ*η^2)*s) 1 (WienerIntrinsicProfile.corrected η ε V μ s)
    let D:ℝ→ℝ:=fun s=>wienerNorm (κGlobal-(Λ*η^2)*s) 2 (WienerIntrinsicProfile.corrected η ε V μ s)
    (∀s∈Icc a (a+T),Summable (fun m=>weight (κGlobal-(Λ*η^2)*s) 1 m*
      ‖WienerIntrinsicProfile.corrected η ε V μ s m‖)) ∧
    ContinuousOn Q (Icc a (a+T)) ∧ IntervalIntegrable D volume a (a+T) ∧
      ∀x∈Icc (0:ℝ) T,∀y∈Icc x T,
        Q (a+y)+(Λ/3)*η^2*(∫s in a+x..a+y,D s)≤Q (a+x)+
          WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(y-x) ∧
        Q (a+y)≤Q (a+x)+WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(y-x):=by
  let a:=t₀/η^2
  let Q:ℝ→ℝ:=fun s=>wienerNorm (κGlobal-(Λ*η^2)*s) 1 (WienerIntrinsicProfile.corrected η ε V μ s)
  let D:ℝ→ℝ:=fun s=>wienerNorm (κGlobal-(Λ*η^2)*s) 2 (WienerIntrinsicProfile.corrected η ε V μ s)
  let q:ℝ→ℝ:=fun s=>wienerNorm (κ-(Λ*η^2)*s) 1 (state ρ η ε g Vₗ μₗ s)
  let d:ℝ→ℝ:=fun s=>wienerNorm (κ-(Λ*η^2)*s) 2 (state ρ η ε g Vₗ μₗ s)
  have hRadius (s:ℝ):κGlobal-(Λ*η^2)*(a+s)=κ-(Λ*η^2)*s:=by
    dsimp only [a]
    rw [hOrigin]
    ring
  have hArray (s:ℝ) (hs:s∈Icc (0:ℝ) T):WienerIntrinsicProfile.corrected η ε V μ (a+s)=state ρ η ε g Vₗ μₗ s:=
    by rw [hShiftV,hShiftμ];exact WienerIntrinsicProfile.corrected_restart_eq hη (hRep s hs)
  have hQ (s:ℝ) (hs:s∈Icc (0:ℝ) T):Q (a+s)=q s:=by
    dsimp only [Q,q]
    rw [hRadius,hArray s hs]
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) T):D (a+s)=d s:=by
    dsimp only [D,d]
    rw [hRadius,hArray s hs]
  have hStopLocal:∀s∈Icc (0:ℝ) T,q s≤K*η^2:=by
    intro s hs
    rw [←hQ s hs]
    exact hStop s hs
  have hLocal:=MaterialRestartStoppedEnergy.source_energy (V:=Vₗ) (μ:=μₗ) (g:=g) (c:=c) (Pe:=Pe)
    (ρ:=ρ) (η:=η) (ε:=ε) (T:=T) hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hPe hcPe he hCD hMoment hU hV hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
    hκ hvloc hSpeed hK hRawSum hRawCap hGrowth hStopLocal hΛ hrange
  have hBack (s:ℝ) (hs:s∈Icc a (a+T)):s-a∈Icc (0:ℝ) T:=by constructor<;>linarith only [hs.1,hs.2]
  have hQBack (s:ℝ) (hs:s∈Icc a (a+T)):Q s=q (s-a):=by
    have hh:=hQ (s-a) (hBack s hs)
    have he:a+(s-a)=s:=by ring
    rwa [he] at hh
  have hDBack (s:ℝ) (hs:s∈Icc a (a+T)):D s=d (s-a):=by
    have hh:=hD (s-a) (hBack s hs)
    have he:a+(s-a)=s:=by ring
    rwa [he] at hh
  have hQC:ContinuousOn Q (Icc a (a+T)):=by
    have hh:=hLocal.2.1.comp (continuous_id.sub continuous_const).continuousOn hBack
    exact hh.congr hQBack
  have hDI:IntervalIntegrable D volume a (a+T):=by
    have hh:=hLocal.2.2.1.comp_sub_right a
    have hh':IntervalIntegrable (fun s=>d (s-a)) volume a (a+T):=by
      simpa only [zero_add,add_comm T a] using hh
    apply hh'.congr
    rw [uIoc_of_le (by linarith only [hT]:a≤a+T)]
    exact fun s hs=>(hDBack s ⟨hs.1.le,hs.2⟩).symm
  have hGlobalSum (s:ℝ) (hs:s∈Icc a (a+T)):
      Summable (fun m=>weight (κGlobal-(Λ*η^2)*s) 1 m*
        ‖WienerIntrinsicProfile.corrected η ε V μ s m‖):=by
    have hh:=hLocal.1 (s-a) (hBack s hs)
    rw [←hRadius (s-a),←hArray (s-a) (hBack s hs)] at hh
    have he:a+(s-a)=s:=by ring
    rwa [he] at hh
  refine ⟨hGlobalSum,hQC,hDI,?_⟩
  intro x hx y hy
  have hyT:y∈Icc (0:ℝ) T:=⟨hx.1.trans hy.1,hy.2⟩
  have hInt:(∫s in x..y,d s)=∫s in a+x..a+y,D s:=by
    calc
      (∫s in x..y,d s)=(∫s in x..y,D (a+s)):=by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hy.1]
        exact fun s hs=>(hD s ⟨hx.1.trans hs.1,hs.2.trans hy.2⟩).symm
      _=∫s in a+x..a+y,D s:=intervalIntegral.integral_comp_add_left D a
  have hE:=hLocal.2.2.2 x hx y hy
  change q y+(Λ/3)*η^2*(∫s in x..y,d s)≤q x+_ ∧ q y≤q x+_ at hE
  rw [hInt,←hQ y hyT,←hQ x hx] at hE
  exact hE

end Source
end EulerLean.Patch.MaterialIntrinsicRestartEnergy
