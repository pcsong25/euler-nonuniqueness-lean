import EulerLean.Patch.MaterialGlobalForcing
import EulerLean.Patch.TransportedWienerPathContinuity
import EulerLean.Patch.WienerIntrinsicProfile

/-!
# Original intrinsic corrected coefficients are continuous

Source PDF86--87. Arbitrary pointwise actual small radial profiles on
available strips are enough. The SAME RLF derives lower-strip path
continuity and hence continuity of their physical coefficients; no
continuous graph choice or local continuous chart germs are supplied.
Genuine profile carriers precede the source-data construction of ONE
global compact exterior and actual original forcing continuity. The
positive inverse-forcing correction keeps the same physical clock.

This proves coefficient continuity only. No continuity of a full
moving norm, energy estimate, endpoint derivative or global analytic
continuation is inferred from pointwise coefficient continuity.
-/

noncomputable section
namespace EulerLean.Patch.MaterialIntrinsicCorrectionContinuity
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

theorem source_continuous {ρ κ η M H ε R A:ℝ}
    (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024) (hH:0<H)
    (hR:0<R) (hηR:η≤R/4)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    {σ:Icc (0:ℝ) H→ℝ} (hκ:∀t,κ≤σ t) (g:Icc (0:ℝ) H→E)
    (hNorm:∀t,‖g t‖≤M) (hReal:∀t,WienerReality.reality (g t)=g t)
    (hHigh:∀t,WienerProjections.low (g t)=0)
    (hProfiles:∀t:Icc (0:ℝ) H,μ t=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκ t)) η
      (∫y:Plane,μ t y • y) (g t))
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,(t,x)∈U)
    (hA:∀t∈Ioo (0:ℝ) H,∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V t) (MaterialDiskForcingTime.firstMoment μ t+z)‖≤A):
    (∀m:ℤ,ContinuousOn (fun t=>WienerIntrinsicProfile.modes η (μ t) m) (Icc (0:ℝ) H)) ∧
      ∀m:ℤ,ContinuousOn (fun t=>WienerIntrinsicProfile.corrected η ε V μ (t/η^2) m)
        (Icc (0:ℝ) H):=by
  have hPath:=TransportedWienerPathContinuity.continuous_path hρ hrk hη hM
    hflow htransport h1 hTop hmass hκ g hNorm hReal hHigh hProfiles
  have hRep (t:Icc (0:ℝ) H):WienerIntrinsicProfile.Represents η (μ t) (σ t)
      (∫y:Plane,μ t y • y) (g t):=
    ⟨(hρ.trans hrk).le.trans (hκ t),(hNorm t).trans (hM.trans (by norm_num)),
      hHigh t,hReal t,hProfiles t⟩
  have hModes (m:ℤ):Continuous (fun t:Icc (0:ℝ) H=>WienerIntrinsicProfile.modes η (μ t) m):=
    (hPath.2.2 m).congr (fun t=>(congrFun (WienerIntrinsicProfile.modes_eq hη (hRep t)) m).symm)
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) H):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (2*η)→μ t x=0:=by
    let a:Icc (0:ℝ) H:=⟨t,ht⟩
    have hp:=initialDensity_properties ((hρ.trans hrk).le.trans (hκ a)) hη
      (∫y:Plane,μ t y • y) (g a) ((hNorm a).trans (hM.trans (by norm_num)))
    filter_upwards [hProfiles a] with x hx
    intro hout
    rw [hx]
    exact hp.2.2.2 x hout
  have hClock:η^2*(H/η^2)=H:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hData:=MaterialGlobalForcing.exists_data (div_pos hH (sq_pos_of_pos hη)) hη hR
    (by positivity:0≤2*η) hηR
    (by simpa only [hClock] using hflow) (by simpa only [hClock] using htransport)
    h1 hTop hmass (by simpa only [hClock] using hCarrier) hU hV hDiv hCurl
    (by simpa only [hClock] using hTube) (by simpa only [hClock] using hA)
  simp only [hClock] at hData
  obtain ⟨_,_,Pe,N,_,_,_,_,_,_,_,hPhysical,_⟩:=hData
  refine ⟨fun m=>continuousOn_iff_continuous_domRestrict.mpr (hModes m),?_⟩
  intro m
  have hInv:ContinuousOn (fun t=>inverse ε (MaterialDiskForcingTime.forcing η V μ (t/η^2)) m)
      (Icc (0:ℝ) H):=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm] using (hPhysical m).div_const (frequency ε m)
    · simpa only [inverse,if_neg hm] using
        (continuousOn_const:ContinuousOn (fun _:ℝ=>(0:ℂ)) (Icc 0 H))
  have hModesOn:ContinuousOn (fun t=>WienerIntrinsicProfile.modes η (μ t) m) (Icc (0:ℝ) H):=
    continuousOn_iff_continuous_domRestrict.mpr (hModes m)
  have hCont:=hModesOn.add hInv
  simpa only [Pi.add_def,WienerIntrinsicProfile.corrected,CircularForcingCorrection.state,
    Pi.add_apply,mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')] using hCont

end EulerLean.Patch.MaterialIntrinsicCorrectionContinuity
