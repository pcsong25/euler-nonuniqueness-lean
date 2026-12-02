/-
Actual uniform admissibility on the prescribed physical interval,
source PDF26/86--87. The initial datum is the literal normalized disk.
Actual source forcing supplies its corrected initial bound. The compact
set of actual admissible prefixes has a genuine greatest element; the
proved original-tag restart extends every nonterminal greatest element.
Thus the final endpoint belongs to the same prefix set. No first hitting
time, global analytic path, continuation/right-extension certificate or
stopped future bound is supplied as an input. Numerical guards are the
ones selected before every scale and history by ContinuationParameters.
-/
import EulerLean.Patch.WienerAdmissibleExtension
import EulerLean.Patch.WienerInitialPrefix
import EulerLean.Patch.MaterialInitialCorrectedBound

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleContinuation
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
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rext,(t,x)∈U)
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
  have hJ:0≤Jgraph:=le_trans (by linarith only [hK,hF]:0≤K+16*DiskForcingCoefficients.boundConstant*A) hGraph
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
  have hηRext:η≤Rext/4:=by linarith only [hηR,hRext]
  have hSphere:∀t∈Ioo (0:ℝ) H,∀z∈Metric.sphere (0:Plane) Rext,
      ‖fderiv ℝ (V t) (MaterialDiskForcingTime.firstMoment μ t+z)‖≤A:=by
    intro t ht z hz
    exact hBound t (Ioo_subset_Icc_self ht) (_+z) (by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero,dist_zero_right] using
        (Metric.sphere_subset_closedBall hz))
  have hInitialBound:=MaterialInitialCorrectedBound.source_bound hη hε hκ hκstar hH
    hflow htransport h1 hTop hmass hInitialProfile hRext hRtag hηRext hCarrier hU hV hDiv hCurl hTube hSphere
  have hAdm0:AdmissibleAt η ε κstar Λ (Jgraph*η^2) Q₀ L V μ 0:=by
    obtain ⟨hσ,g,hgn,hgr,hgh,hgμ,_⟩:=WienerInitialPrefix.initial_admissible
      hη hκ (mul_nonneg hJ hηsq.le) hInitialProfile (ε:=ε) (Λ:=Λ) (L:=L) (V:=V)
    refine ⟨hσ,g,hgn,hgr,hgh,hgμ,?_⟩
    simpa only [Q₀,F,mul_zero,sub_zero,zero_div,add_zero] using hInitialBound.2
  have hZero:(0:ℝ)∈S:=by
    refine ⟨⟨le_rfl,hH.le⟩,?_⟩
    intro t ht
    have he:t=0:=le_antisymm ht.2 ht.1
    simpa only [he] using hAdm0
  have hCompact:IsCompact S:=WienerAdmissiblePrefix.isCompact_prefixes
    hη hε hρ hrk hMprefix hH hκstar hΛ0 hL hRange hflow htransport h1 hTop hmass
    hRext hRtag hηRext hCarrier hU hV hDiv hCurl hTube hSphere
  obtain ⟨T,hGreat⟩:=hCompact.exists_isGreatest ⟨0,hZero⟩
  have hFinal:T=H:=by
    by_contra hn
    have hT:T∈S:=hGreat.1
    have hlt:T<H:=lt_of_le_of_ne hT.1.2 hn
    have hBudget:Q₀+C*η^2*H<K*η^2:=by
      have hh:=mul_lt_mul_of_pos_right hTime hηsq
      dsimp only [Q₀,F,C]
      nlinarith only [hh]
    obtain ⟨d,hd,hEnd,hFuture⟩:=WienerAdmissibleExtension.exists_right_extension
      hH hη hε hκstar hΛ0 hρ hrk hK hKloc hRext hRtag hA hM hRange hGraph
      hRestartCap hStopCap hηR hSlope hAbsorb hBudget hflow htransport h1 hTop hmass hμ hCarrier
      hU hV hDiv hCurl hTube hBound hMat hfield hT.1 hlt (hT.2 T ⟨hT.1.1,le_rfl⟩)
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

end EulerLean.Patch.WienerAdmissibleContinuation
