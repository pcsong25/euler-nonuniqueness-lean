import EulerLean.Patch.MaterialSourceEndpointCorrectedBound
import EulerLean.Patch.WienerIntrinsicProfile
import Mathlib.Topology.Sequences

/-!
# Closed actual material-profile prefixes

Source PDF26/86--87 continuation. Admissibility is actual real/high/small
profile membership of the ORIGINAL tag at the global paper strip, plus
the budget on the SAME intrinsic corrected array and physical clock.
It contains no PDE, energy law, local existence or continuation field.

At a limit approached from below, actual RLF/transport and local exterior
data derive the endpoint profile and corrected bound. The combined array
is identified BEFORE its weighted norm, retaining inverse-force
cancellation and the original budget. Every earlier time belongs to an
approximating prefix. No density/moment limit, endpoint chart, forcing
regularity or closedness certificate is supplied as an input.
-/

noncomputable section
namespace EulerLean.Patch.WienerAdmissiblePrefix
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

def AdmissibleAt (η ε κstar Λ M Q₀ L:ℝ) (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (t:ℝ):Prop:=
  ∃hσ:0≤κstar-Λ*t,∃g:E,‖g‖≤M ∧ WienerReality.reality g=g ∧ WienerProjections.low g=0 ∧
    μ t=ᵐ[volume] initialDensity hσ η (MaterialDiskForcingTime.firstMoment μ t) g ∧
      wienerNorm (κstar-Λ*t) 1 (WienerIntrinsicProfile.corrected η ε V μ (t/η^2))≤Q₀+L*t

def prefixes (η ε κstar Λ M Q₀ L H:ℝ) (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ):Set ℝ:=
  {T | T∈Icc (0:ℝ) H ∧ ∀t∈Icc (0:ℝ) T,AdmissibleAt η ε κstar Λ M Q₀ L V μ t}

theorem mem_of_le {η ε κstar Λ M Q₀ L H s T:ℝ} {V:ℝ→Plane→Plane} {μ:ℝ→Plane→ℝ}
    (hT:T∈prefixes η ε κstar Λ M Q₀ L H V μ) (hs:0≤s) (hsT:s≤T):
    s∈prefixes η ε κstar Λ M Q₀ L H V μ:=
  ⟨⟨hs,hsT.trans hT.1.2⟩,fun t ht=>hT.2 t ⟨ht.1,ht.2.trans hsT⟩⟩

section Source
variable {η ε κstar Λ M Q₀ L H ρ κmin:ℝ} (hη:0<η) (hε:ε^2=1)
variable (hρ:0<ρ) (hrk:ρ<κmin) (hM:M≤1/1024) (hH:0<H)
variable (hκstar:κstar≤1/4) (hΛ:0≤Λ) (hL:0≤L)
variable (hRange:∀t∈Icc (0:ℝ) H,κmin≤κstar-Λ*t)
variable {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
variable {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
variable (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
variable {R Rtag A:ℝ} (hR:0<R) (hRtag:0≤Rtag) (hηR:η≤R/4)
variable (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
  x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
variable {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
variable (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
variable (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable (hTube:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R,(t,x)∈U)
variable (hA:∀t∈Ioo (0:ℝ) H,∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V t) (MaterialDiskForcingTime.firstMoment μ t+z)‖≤A)
include hη hε hρ hrk hM hH hκstar hΛ hL hRange hflow htransport h1 hTop hmass
include hR hRtag hηR hCarrier hU hV hDiv hCurl hTube hA

theorem at_limit_from_below {τ:ℝ} (hτ:τ∈Icc (0:ℝ) H) {ts:ℕ→ℝ}
    (hts:∀n,ts n∈Icc (0:ℝ) H) (hlim:Tendsto ts atTop (𝓝 τ)) (hle:∀n,ts n≤τ)
    (hAdm:∀n,AdmissibleAt η ε κstar Λ M Q₀ L V μ (ts n)):
    AdmissibleAt η ε κstar Λ M Q₀ L V μ τ:=by
  classical
  choose hσ g hNorm hReal hHigh hProfiles hBudget using hAdm
  let κ:=κstar-Λ*τ
  let σ:ℕ→ℝ:=fun n=>κstar-Λ*ts n
  have hrκ:ρ<κ:=hrk.trans_le (hRange τ hτ)
  have hκn (n:ℕ):κ≤σ n:=by
    dsimp only [κ,σ]
    nlinarith only [mul_le_mul_of_nonneg_left (hle n) hΛ]
  have hσmax (n:ℕ):σ n≤1/4:=by
    dsimp only [σ]
    linarith only [mul_nonneg hΛ (hts n).1,hκstar]
  have hRep (n:ℕ):WienerIntrinsicProfile.Represents η (μ (ts n)) (σ n)
      (MaterialDiskForcingTime.firstMoment μ (ts n)) (g n):=
    ⟨hσ n,(hNorm n).trans (hM.trans (by norm_num)),hHigh n,hReal n,hProfiles n⟩
  have hArray (n:ℕ):WienerIntrinsicProfile.corrected η ε V μ (ts n/η^2)=
      CircularForcingCorrection.state ε (coefficients (weight (σ n) 1) (g n))
        (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)):=by
    unfold WienerIntrinsicProfile.corrected
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne'),WienerIntrinsicProfile.modes_eq hη (hRep n)]
  have hBudget' (n:ℕ):wienerNorm (σ n) 1 (CircularForcingCorrection.state ε
      (coefficients (weight (σ n) 1) (g n)) (MaterialDiskForcingTime.forcing η V μ (ts n/η^2)))≤Q₀+L*τ:=by
    have hh:=hBudget n
    rw [hArray n] at hh
    have hCost:=mul_le_mul_of_nonneg_left (hle n) hL
    linarith only [hh,hCost]
  obtain ⟨G,hGN,hGR,hGH,hGμ,_,hGQ⟩:=MaterialSourceEndpointCorrectedBound.source_at_limit hρ hrκ hη hM hH
    hflow htransport h1 hTop hmass hτ hts hlim hκn g hNorm hReal hHigh hProfiles
    hε hR hRtag hηR hCarrier hU hV hDiv hCurl hTube hA hσmax hBudget'
  have hκ:0≤κ:=hρ.le.trans hrκ.le
  have hRepG:WienerIntrinsicProfile.Represents η (μ τ) κ
      (MaterialDiskForcingTime.firstMoment μ τ) G:=
    ⟨hκ,hGN.trans (hM.trans (by norm_num)),hGH,hGR,hGμ⟩
  refine ⟨hκ,G,hGN,hGR,hGH,hGμ,?_⟩
  unfold WienerIntrinsicProfile.corrected
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne'),WienerIntrinsicProfile.modes_eq hη hRepG]
  exact hGQ

theorem isClosed_prefixes:IsClosed (prefixes η ε κstar Λ M Q₀ L H V μ):=by
  apply IsSeqClosed.isClosed
  intro ts τ hts hlim
  have hτ:τ∈Icc (0:ℝ) H:=isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall (fun n=>(hts n).1))
  by_cases hbig:∃n,τ≤ts n
  · obtain ⟨n,hn⟩:=hbig
    exact ⟨hτ,fun t ht=>(hts n).2 t ⟨ht.1,ht.2.trans hn⟩⟩
  have hle (n:ℕ):ts n≤τ:=(lt_of_not_ge (fun hn=>hbig ⟨n,hn⟩)).le
  have hend:=at_limit_from_below hη hε hρ hrk hM hH hκstar hΛ hL hRange hflow htransport
    h1 hTop hmass hR hRtag hηR hCarrier hU hV hDiv hCurl hTube hA hτ
    (fun n=>(hts n).1) hlim hle (fun n=>(hts n).2 (ts n) ⟨(hts n).1.1,le_rfl⟩)
  refine ⟨hτ,?_⟩
  intro t ht
  by_cases he:t=τ
  · simpa only [he] using hend
  have hlt:t<τ:=lt_of_le_of_ne ht.2 he
  obtain ⟨n,hn⟩:=(hlim.eventually (lt_mem_nhds hlt)).exists
  exact (hts n).2 t ⟨ht.1,hn.le⟩

theorem isCompact_prefixes:IsCompact (prefixes η ε κstar Λ M Q₀ L H V μ):=
  isCompact_Icc.of_isClosed_subset
    (isClosed_prefixes hη hε hρ hrk hM hH hκstar hΛ hL hRange hflow htransport
      h1 hTop hmass hR hRtag hηR hCarrier hU hV hDiv hCurl hTube hA)
    (fun _ ht=>ht.1)

end Source
end EulerLean.Patch.WienerAdmissiblePrefix
