import EulerLean.Patch.WienerAdmissiblePrefix
import EulerLean.Patch.MaterialSourceEndpointCorrectedBoundC0

/-!
# Closed original admissible prefixes from actual C0 exterior data

Source PDF pp.26,86--87. Reuse the LITERAL existing AdmissibleAt and
prefixes: the ORIGINAL transported tag, physical time and intrinsic
corrected array are unchanged. No new admissibility predicate is added.

Closed-time exterior continuity and honest per-time open spatial domains,
actual differentiability/div-curl and full-ball/sphere derivative data
supply genuine forcing coefficient limits and weighted summability through
the proved C0 endpoint bound. There is no time derivative or temporal
infinity premise. Variable analytic radii, original profile compactness
and the inverse-force cancellation remain in the SAME combined array
before its norm is bounded at the endpoint. Sequential closedness and
compactness then follow from that actual endpoint result.

Provisional own-centroid carrier and the stated closed spatial data remain
honest inputs. No endpoint chart, forcing membership/limit, closedness,
continuation, local existence or desired PDE certificate is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissiblePrefixC0
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {η ε κstar Λ M Q₀ L H ρ κmin:ℝ} (hη:0<η) (hε:ε^2=1)
variable (hρ:0<ρ) (hrk:ρ<κmin) (hM:M≤1/1024)
variable (hκstar:κstar≤1/4) (hΛ:0≤Λ) (hL:0≤L)
variable (hRange:∀t∈Icc (0:ℝ) H,κmin≤κstar-Λ*t)
variable {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
variable {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
variable (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
variable {R Rtag A:ℝ} (hR:0<R) (hRtag:0≤Rtag) (hηR:η≤R/4)
variable (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
  x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
variable {V:ℝ→Plane→Plane}
variable (hV:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
variable {U:ℝ→Set Plane} (hU:∀t∈Icc (0:ℝ) H,IsOpen (U t))
variable (hDV:∀t∈Icc (0:ℝ) H,DifferentiableOn ℝ (V t) (U t))
variable (hDiv:∀t∈Icc (0:ℝ) H,∀x∈U t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
variable (hCurl:∀t∈Icc (0:ℝ) H,∀x∈U t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
variable (hBall:∀t∈Icc (0:ℝ) H,Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R⊆U t)
variable (hA:∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment μ t) R,
  ‖fderiv ℝ (V t) x‖≤A)
include hη hε hρ hrk hM hκstar hΛ hL hRange hflow htransport h1 hTop hmass
include hR hRtag hηR hCarrier hV hU hDV hDiv hCurl hBall hA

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
  obtain ⟨G,hGN,hGR,hGH,hGμ,_,hGQ⟩:=MaterialSourceEndpointCorrectedBoundC0.source_at_limit hρ hrκ hη hM
    hflow htransport h1 hTop hmass hτ hts hlim hκn g hNorm hReal hHigh hProfiles
    hε hR hRtag hηR hCarrier hV hU hDV hDiv hCurl hBall hA hσmax hBudget'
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
  have hend:=at_limit_from_below hη hε hρ hrk hM hκstar hΛ hL hRange hflow htransport
    h1 hTop hmass hR hRtag hηR hCarrier hV hU hDV hDiv hCurl hBall hA hτ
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
    (isClosed_prefixes hη hε hρ hrk hM hκstar hΛ hL hRange hflow htransport
      h1 hTop hmass hR hRtag hηR hCarrier hV hU hDV hDiv hCurl hBall hA)
    (fun _ ht=>ht.1)

end Source
end EulerLean.Patch.WienerAdmissiblePrefixC0
