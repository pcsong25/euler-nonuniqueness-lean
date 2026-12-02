import EulerLean.Patch.WienerAdmissibleExtensionC1
import EulerLean.Patch.WienerAdmissiblePrefixC0
import EulerLean.Patch.WienerInitialPrefix
import EulerLean.Patch.MaterialInitialCorrectedBoundC0

/-!
# Actual whole-interval admissibility from closed C0 and interior C1 data

Source PDF pp.26,86--87. The original transported zero-chart disk gives
its actual corrected initial budget. Genuine closed C0 profile-prefix
compactness and actual C1 inherited restart/right extension remove the
maximal-prefix stop. The SAME intrinsic corrected array, physical time,
initial correction and original age are retained. Closed endpoint data
are spatial; no endpoint time jet or joint temporal infinity is assumed.
The original RLF, provisional carrier, actual local drift split and
stated spatial/material bounds remain honest analytic inputs. No global
graph, forcing/energy law or continuation certificate is incoming.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissibleContinuationC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem admissible_all {H η ε κstar Λ K Kloc Jgraph ρ κmin Rext Rtag A M:ℝ}
    (hH:0<H) (hη:0<η) (hε:ε^2=1) (hκstar:κstar≤1/4) (hΛ0:0≤Λ)
    (hρ:0<ρ) (hrk:ρ<κmin) (hK:0≤K) (hKloc:0<Kloc) (hRext:0<Rext) (hRtag:0≤Rtag)
    (hA:0≤A) (hM:0≤M)
    (hRange:∀t∈Icc (0:ℝ) H,κmin≤κstar-Λ*t)
    (hGraph:K+16*DiskForcingCoefficients.boundConstant*A≤Jgraph)
    (hRestartCap:Jgraph*η^2≤Kloc*η^2/8)
    (hStopCap:Kloc*η^2≤min ((Rext/32)/64) (1/1024:ℝ)) (hηR:η≤(Rext/32)/16)
    (hSlope:(3/2:ℝ)*(32768*Kloc+2000*A)+Kloc<Λ)
    (hAbsorb:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hTime:WienerMaterialResidualTame.boundConstant A M*(K+1)*H<
      K-16*DiskForcingCoefficients.boundConstant*A)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (hCarrier:∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
    (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
    (hSlice:∀t∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext))
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (MaterialDiskForcingTime.firstMoment μ p.1) Rext})
    (hDivClosed:∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      LinearMap.trace ℝ Plane (fderiv ℝ (V t) x).toLinearMap=0)
    (hCurlClosed:∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext,
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Ioo (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
    (hBound:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖fderiv ℝ (V t) x‖≤A)
    (hMat:∀t∈Ioo (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,x)‖≤M)
    (hfield:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,
      u t x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x)
    {b₀:Plane} (hInitial:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀)):
    ∀t∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ (Jgraph*η^2)
      (16*DiskForcingCoefficients.boundConstant*A*η^2)
      (WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2) V μ t:=by
  let F:ℝ:=16*DiskForcingCoefficients.boundConstant*A
  let C:ℝ:=WienerMaterialResidualTame.boundConstant A M*(K+1)
  let Q₀:ℝ:=F*η^2
  let L:ℝ:=C*η^2
  let S:Set ℝ:=prefixes η ε κstar Λ (Jgraph*η^2) Q₀ L H V μ
  have hηsq:0<η^2:=sq_pos_of_pos hη
  have hF:0≤F:=by have hh:=DiskForcingCoefficients.boundConstant_pos.le;dsimp only [F];positivity
  have hJ0:0≤Jgraph:=le_trans (by linarith only [hK,hF]:0≤K+16*DiskForcingCoefficients.boundConstant*A) hGraph
  have hC:0≤C:=by
    have hh:=zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA hM)
    dsimp only [C];positivity
  have hL:0≤L:=mul_nonneg hC hηsq.le
  have hMprefix:Jgraph*η^2≤1/1024:=by
    have hh:Kloc*η^2≤1/1024:=hStopCap.trans (min_le_right _ _)
    linarith only [hRestartCap,hh]
  have hκ:0≤κstar:=by
    have hh:=hRange 0 ⟨le_rfl,hH.le⟩
    simp only [mul_zero,sub_zero] at hh
    exact hρ.le.trans (hrk.le.trans hh)
  have hInitialProfile:μ 0=ᵐ[volume] initialDensity hκ η b₀ (0:E):=by
    rw [WienerInitialPrefix.density_zero hκ hη b₀]
    exact hInitial
  let Usp:ℝ→Set Plane:=fun t=>Metric.ball (MaterialDiskForcingTime.firstMoment μ t) Rext
  have hUsp (t:ℝ) (_ht:t∈Icc (0:ℝ) H):IsOpen (Usp t):=Metric.isOpen_ball
  have hDVsp (t:ℝ) (ht:t∈Icc (0:ℝ) H):DifferentiableOn ℝ (V t) (Usp t):=
    (hSlice t ht).differentiableOn (by simp)
  have hDivsp (t:ℝ) (ht:t∈Icc (0:ℝ) H) (x:Plane) (hx:x∈Usp t):
      PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    rw [PlanarDivCurl.divergenceMap_apply]
    exact hDivClosed t ht x hx
  have hCurlsp (t:ℝ) (ht:t∈Icc (0:ℝ) H) (x:Plane) (hx:x∈Usp t):
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0:=hCurlClosed t ht x hx
  have hHalf:0<Rext/2:=half_pos hRext
  have hηHalf:η≤(Rext/2)/4:=by linarith only [hηR,hRext]
  have hBallHalf (t:ℝ) (_ht:t∈Icc (0:ℝ) H):
      Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) (Rext/2)⊆Usp t:=
    Metric.closedBall_subset_ball (by linarith only [hRext])
  have hSphere:∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment μ t) (Rext/2),
      ‖fderiv ℝ (V t) x‖≤A:=by
    intro t ht x hx
    exact hBound t ht x (Metric.closedBall_subset_closedBall (by linarith only [hRext])
      (Metric.sphere_subset_closedBall hx))
  have hInitialBound:=MaterialInitialCorrectedBoundC0.source_bound hη hε hκ hκstar hH
    hflow htransport h1 hTop hmass hInitialProfile hHalf hRtag hηHalf hCarrier
    hVC hUsp hDVsp hDivsp hCurlsp hBallHalf hSphere
  have hAdm0:AdmissibleAt η ε κstar Λ (Jgraph*η^2) Q₀ L V μ 0:=by
    obtain ⟨hσ,g,hgn,hgr,hgh,hgμ,_⟩:=WienerInitialPrefix.initial_admissible
      hη hκ (mul_nonneg hJ0 hηsq.le) hInitialProfile (ε:=ε) (Λ:=Λ) (L:=L) (V:=V)
    refine ⟨hσ,g,hgn,hgr,hgh,hgμ,?_⟩
    simpa only [Q₀,F,mul_zero,sub_zero,zero_div,add_zero] using hInitialBound.2
  have hZero:(0:ℝ)∈S:=by
    refine ⟨⟨le_rfl,hH.le⟩,?_⟩
    intro t ht
    have he:t=0:=le_antisymm ht.2 ht.1
    simpa only [he] using hAdm0
  have hCompact:IsCompact S:=WienerAdmissiblePrefixC0.isCompact_prefixes
    hη hε hρ hrk hMprefix hκstar hΛ0 hL hRange hflow htransport h1 hTop hmass
    hHalf hRtag hηHalf hCarrier hVC hUsp hDVsp hDivsp hCurlsp hBallHalf hSphere
  obtain ⟨T,hGreat⟩:=hCompact.exists_isGreatest ⟨0,hZero⟩
  have hFinal:T=H:=by
    by_contra hn
    have hT:T∈S:=hGreat.1
    have hlt:T<H:=lt_of_le_of_ne hT.1.2 hn
    have hBudget:Q₀+C*η^2*H<K*η^2:=by
      have hh:=mul_lt_mul_of_pos_right hTime hηsq
      dsimp only [Q₀,F,C]
      nlinarith only [hh]
    obtain ⟨d,hd,hEnd,hFuture⟩:=WienerAdmissibleExtensionC1.exists_right_extension
      hH hη hε hκstar hΛ0 hρ hrk hK hKloc hRext hRtag hA hM hRange hGraph
      hRestartCap hStopCap hηR hSlope hAbsorb hBudget hflow htransport h1 hTop hmass hμ hCarrier
      hU hVC hV hG hSlice hJ hDivClosed hCurlClosed hDiv hCurl hTube hBound hMat hfield hT.1 hlt (hT.2 T ⟨hT.1.1,le_rfl⟩)
    have hNext:T+d∈S:=by
      refine ⟨⟨by linarith only [hT.1.1,hd],hEnd⟩,?_⟩
      intro t ht
      by_cases htT:t≤T
      · exact hT.2 t ⟨ht.1,htT⟩
      · exact hFuture t ⟨(lt_of_not_ge htT).le,ht.2⟩
    have hh:T+d≤T:=hGreat.2 hNext
    linarith only [hd,hh]
  rw [hFinal] at hGreat
  exact hGreat.1.2

end EulerLean.Patch.WienerAdmissibleContinuationC1
