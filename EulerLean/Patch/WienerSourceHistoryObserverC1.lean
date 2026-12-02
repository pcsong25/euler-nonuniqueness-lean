import EulerLean.Patch.WienerSourceContractC1
import EulerLean.Patch.SourceInteriorNormBoundsC1
import EulerLean.Patch.WienerAdmissibleObserverC0

/-!
# Actual source histories give the strong observer comparison

Source PDF27 (3.19), PDF88. The literal ordinary C0/C1 History inputs
first derive actual centroid continuity and FULL closed-tube spatial caps
from the original disk transport and raw interior budget. Restricting to
any actual closed prefix preserves the SAME density, exterior and clock.
The proved C0 observer consumer then derives BOTH genuine weighted
integrals before its original averaging-error identity and strong eta^4
Delta estimate. Delta retains the FULL original radius R. The factor192
comes from static estimates on R/2 inside the honest smooth OPEN R ball.
Actual admissibility and intrinsic modes are upstream proved outputs;
no observer identity, weighted integrability, supplied centroid regularity,
Delta derivative or exterior time-infinity is assumed here.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerSourceHistoryObserverC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAreaChart WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

theorem bound {T₀ H η ε κ Λ J Q₀ L ρ R M:ℝ}
    (hT₀:0<T₀) (hH:0≤H) (hHT:H≤T₀) (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hR:0<R) (hηR:η≤R/8) (hM:0≤M) (hCap:J*η^2≤1/1024)
    {u X Y:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
    {V:Fin 2→ℝ→Plane→Plane} {U:Fin 2→Set (ℝ×Plane)} {b₀:Fin 2→Plane}
    (hHistory:∀i,WienerSourceContractC1.History (T:=T₀) (η:=η) (ε:=ε) (R:=R) (M:=M)
      (u i) (X i) (Y i) (μ i) (μ₀ i) (V i) (U i) (b₀ i))
    (hAd:∀i,∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Fin 2→Icc (0:ℝ) H→E)
    (hModes:∀i,∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g i t)=WienerIntrinsicProfile.modes η (μ i t)):
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    ContinuousOn Δ (Icc 0 H) ∧ IntervalIntegrable Δ volume 0 H ∧
      ∀t:Icc (0:ℝ) H,
        let D:=wienerNorm (κ/2-Λ*t) 1 (coefficients (weight ρ 1) (g 0 t-g 1 t))
        let O:=fun i:Fin 2=>(∫x:Plane,μ i t x • V i t x)-V i t (MaterialDiskForcingTime.firstMoment (μ i) t)
        (∀i,Integrable (fun x:Plane=>μ i t x • V i t x) volume ∧
          Integrable (fun y:Plane=>RadialAreaCentroid.density
            (WienerRadialChart.radius hρ (coordinate hρ (g i t))) y •
              V i t (MaterialDiskForcingTime.firstMoment (μ i) t+η • y)) volume ∧
          O i=RadialExteriorAveragingError.error η (V i t) (MaterialDiskForcingTime.firstMoment (μ i) t)
            (radialCoefficients hρ (g i t))) ∧
          ‖O 0-O 1‖≤192*η^2/R*(M*D+J*η^2*Δ t):=by
  classical
  simp only [WienerSourceContractC1.History] at hHistory
  choose hflow hTr hμ hSupport hU hVC hV hG hSlice hJac hDivClosed hCurlClosed
    hDiv hCurl hTube hNorm hfield hInitial using hHistory
  have hData (i:Fin 2):=SourceInteriorNormBoundsC1.source_bounds hR hT₀ hM hη
    (hflow i) (hTr i) (hInitial i) (hSupport i) (hU i) (hG i) (hTube i) (hJac i) (hNorm i)
  have htOrig (t:ℝ) (ht:t∈Icc (0:ℝ) H):t∈Icc (0:ℝ) T₀:=⟨ht.1,ht.2.trans hHT⟩
  exact WienerAdmissibleObserverC0.bound hH hρ hη hκ hR hηR hM hCap hAd hRange g hModes
    (fun i=>(hData i).1.mono (Icc_subset_Icc le_rfl hHT))
    (fun i=>(hVC i).mono (fun p hp=>⟨htOrig p.1 hp.1,mem_univ p.2⟩))
    (fun i t ht=>hSlice i t (htOrig t ht))
    (fun i=>(hJac i).mono (fun p hp=>⟨htOrig p.1 hp.1,hp.2⟩))
    (fun i t ht=>hDivClosed i t (htOrig t ht))
    (fun i t ht=>hCurlClosed i t (htOrig t ht))
    (fun i t ht=>(hData i).2.1 t (htOrig t ht))

end EulerLean.Patch.WienerSourceHistoryObserverC1
