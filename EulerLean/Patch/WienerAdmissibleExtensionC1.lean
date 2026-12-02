import EulerLean.Patch.WienerAdmissiblePrefix
import EulerLean.Patch.WienerInheritedRestartC1
import EulerLean.Patch.CompactMatchingStreamC0
import EulerLean.Patch.MaterialRestartTubeBounds
import EulerLean.Patch.WienerAvailableRadiusState

/-!
# Actual C0/C1 right extension of the literal material-profile prefix

Source PDF26/86--87. The legitimate provisional carrier and original RLF
first give actual centroid continuity, a uniform tube window and a true
compact exterior speed from CLOSED V continuity. Closed spatial smoothness,
actual Jacobian continuity and divergence zero construct ONE compact Pe
inside the proof. Actual V/Jacobian C1 is required only on the interior tube. An admissible endpoint is used as the literal
initial profile of ONE uniform material restart. Its initial corrected
budget is the OLD intrinsic value, and the remaining global budget gives
the restart's actual inherited budget without a triangle reset.

The constructed original-tag identity, sharp graph sums and exact
intrinsic correction then give admissibility at every future time in a
positive original physical interval. Available-radius states are chosen
only AFTER genuine sums and caps. No incoming contour path, source ODE,
forcing continuity, energy law, auxiliary transport or right-extension
certificate is assumed. This does not itself take a maximal prefix.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissibleExtensionC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem exists_right_extension {H η ε κstar Λ K Kloc Jgraph Q₀ ρ κmin Rext Rtag A M t₀:ℝ}
    (hH:0<H) (hη:0<η) (hε:ε^2=1) (hκstar:κstar≤1/4) (hΛ0:0≤Λ)
    (hρ:0<ρ) (hrk:ρ<κmin) (hK:0≤K) (hKloc:0<Kloc) (hRext:0<Rext) (hRtag:0≤Rtag)
    (hA:0≤A) (hM:0≤M)
    (hRange:∀t∈Icc (0:ℝ) H,κmin≤κstar-Λ*t)
    (hGraph:K+16*DiskForcingCoefficients.boundConstant*A≤Jgraph)
    (hRestartCap:Jgraph*η^2≤Kloc*η^2/8)
    (hStopCap:Kloc*η^2≤min ((Rext/32)/64) (1/1024:ℝ)) (hηR:η≤(Rext/32)/16)
    (hSlope:(3/2:ℝ)*(32768*Kloc+2000*A)+Kloc<Λ)
    (hAbsorb:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hBudget:Q₀+WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2*H<K*η^2)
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
    (ht₀:t₀∈Icc (0:ℝ) H) (htH:t₀<H)
    (hAdm:AdmissibleAt η ε κstar Λ (Jgraph*η^2) Q₀
      (WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2) V μ t₀):
    ∃d>0,t₀+d≤H ∧ ∀t∈Icc t₀ (t₀+d),AdmissibleAt η ε κstar Λ (Jgraph*η^2) Q₀
      (WienerMaterialResidualTame.boundConstant A M*(K+1)*η^2) V μ t:=by
  let b:=MaterialDiskForcingTime.firstMoment μ
  let R:=Rext/32
  let κ:=κstar-Λ*t₀
  let C:=WienerMaterialResidualTame.boundConstant A M*(K+1)
  let L:=C*η^2
  let Smax:=(H-t₀)/η^2
  have hR:0<R:=by dsimp only [R];positivity
  have hηsq:0<η^2:=sq_pos_of_pos hη
  have hSmax:0<Smax:=div_pos (sub_pos.mpr htH) hηsq
  have hC:0≤C:=by
    have hc:=zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA hM)
    dsimp only [C]
    positivity
  have hL:0≤L:=mul_nonneg hC hηsq.le
  obtain ⟨hb₀,δ,hδ,Ubound,hUbound,hWindows⟩:=MaterialRestartTubeBounds.of_carried_transport hRext hRtag
    hflow htransport h1 hTop hmass hCarrier hVC (fun t ht x _=>⟨ht,mem_univ x⟩)
  have hb:ContinuousOn b (Icc (0:ℝ) H):=hb₀
  have hVCtube:ContinuousOn (Function.uncurry V)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (b p.1) Rext}:=
    hVC.mono (fun p hp=>⟨hp.1,mem_univ p.2⟩)
  obtain ⟨Pe,N,B,hPC,hPs,hPD,hPH,hPS,hB,hPB,hN,hTN,hNU,hMatch⟩:=
    CompactMatchingStreamC0.exists_compact_stream hH.le hRext
      (by linarith only [hRext]:Rext/2<Rext) hb hVCtube hSlice hJ hDivClosed
  let P:=min δ (H-t₀)
  have hP:0<P:=lt_min hδ (sub_pos.mpr htH)
  have hPend:t₀+P≤H:=by dsimp only [P];linarith only [min_le_right δ (H-t₀)]
  have htGlobal (t:ℝ) (ht:t∈Icc t₀ (t₀+P)):t∈Icc (0:ℝ) H:=
    ⟨ht₀.1.trans ht.1,ht.2.trans hPend⟩
  have hWindow (t:ℝ) (ht:t∈Icc t₀ (t₀+P)):
      Metric.closedBall (b t₀) (8*R)⊆Metric.closedBall (b t) (Rext/2) ∧
      ∀x∈Metric.closedBall (b t₀) (8*R),‖V t x‖≤Ubound:=by
    have hdist:dist t t₀≤δ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hp:P≤δ:=min_le_left _ _
      linarith only [ht.2,hp]
    have hh:=hWindows t₀ ht₀ t (htGlobal t ht) hdist
    constructor
    · simpa only [b,R,TransportMoment.centroid,MaterialDiskForcingTime.firstMoment,
        show 8*(Rext/32)=Rext/4 by ring] using hh.1
    · intro x hx
      exact (hh.2 x (by simpa only [b,R,TransportMoment.centroid,MaterialDiskForcingTime.firstMoment,
        show 8*(Rext/32)=Rext/4 by ring] using hx)).2
  have hBig (t:ℝ) (ht:t∈Icc t₀ (t₀+P)) (x:Plane) (hx:x∈Metric.closedBall (b t₀) (8*R)):
      x∈Metric.closedBall (b t) Rext:=
    Metric.closedBall_subset_closedBall (by linarith only [hRext]:Rext/2≤Rext) ((hWindow t ht).1 hx)
  obtain ⟨hκ,g₀,hgNorm,hgReal,hgHigh,hgAE,hQ₀⟩:=hAdm
  have hrκ:ρ<κ:=hrk.trans_le (hRange t₀ ht₀)
  have hκq:κ≤1/4:=by dsimp only [κ];linarith only [mul_nonneg hΛ0 ht₀.1,hκstar]
  have hStop0:0<Kloc*η^2:=mul_pos hKloc hηsq
  have hgInit:‖g₀‖≤Kloc*η^2/8:=hgNorm.trans hRestartCap
  have hMsmall:Jgraph*η^2≤1/64:=by
    have he:=hStopCap.trans (min_le_right _ _)
    linarith only [hRestartCap,he]
  have hg64:‖g₀‖≤1/64:=hgNorm.trans hMsmall
  have hRep:WienerIntrinsicProfile.Represents η (μ t₀) κ (b t₀) g₀:=
    ⟨hκ,hg64,hgHigh,hgReal,hgAE⟩
  have hInitArray:WienerIntrinsicProfile.corrected η ε V μ (t₀/η^2)=
      CircularForcingCorrection.state ε (coefficients (weight κ 1) g₀)
        (MaterialDiskForcingTime.forcing η V μ (t₀/η^2)):=by
    unfold WienerIntrinsicProfile.corrected
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne'),WienerIntrinsicProfile.modes_eq hη hRep]
  have hRemaining:0≤κ-(Λ*η^2)*Smax:=by
    have hClock:η^2*Smax=H-t₀:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
    have hh:=hRange H ⟨hH.le,le_rfl⟩
    dsimp only [κ]
    have hp:0≤κmin:=hρ.le.trans hrk.le
    have he:=congrArg (fun x:ℝ=>Λ*x) hClock
    nlinarith only [hh,hp,he]
  have hAbsε:|ε|=1:=by
    have hh:|ε| ^2=1:=by simpa only [sq_abs] using hε
    nlinarith only [hh,abs_nonneg ε]
  have hSpeed:(3/2:ℝ)*(32768*|ε| *(Kloc*η^2)+2000*A*η^2)+Kloc*η^2<Λ*η^2:=by
    rw [hAbsε]
    nlinarith only [mul_lt_mul_of_pos_right hSlope hηsq]
  have hBudgetLocal:wienerNorm κ 1 (CircularForcingCorrection.state ε (coefficients (weight κ 1) g₀)
      (MaterialDiskForcingTime.forcing η V μ (t₀/η^2)))+C*η^4*Smax<K*η^2:=by
    have hCost:C*η^4*Smax=L*(H-t₀):=by
      dsimp only [Smax,L]
      field_simp [pow_ne_zero 2 hη.ne']
    rw [hCost,←hInitArray]
    change wienerNorm κ 1 (WienerIntrinsicProfile.corrected η ε V μ (t₀/η^2))+L*(H-t₀)<K*η^2
    have hWorld:Q₀+L*H<K*η^2:=hBudget
    have hStart:wienerNorm κ 1 (WienerIntrinsicProfile.corrected η ε V μ (t₀/η^2))≤Q₀+L*t₀:=hQ₀
    nlinarith only [hWorld,hStart]
  have hMatLocal:∀t∈Ioo t₀ (t₀+P),∀z∈Metric.sphere (0:Plane) R,
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (deriv (MaterialDiskForcingTime.firstMoment μ) t) (t,MaterialDiskForcingTime.firstMoment μ t+z)‖≤M:=by
    intro t ht z hz
    have ht':t∈Ioo (0:ℝ) H:=⟨ht₀.1.trans_lt ht.1,ht.2.trans_le hPend⟩
    have hz':MaterialDiskForcingTime.firstMoment μ t+z∈Metric.closedBall (b t) Rext:=by
      rw [Metric.mem_closedBall,dist_eq_norm]
      change ‖b t+z-b t‖≤Rext
      rw [add_sub_cancel_left]
      have hn:‖z‖=R:=by simpa only [Metric.mem_sphere,dist_zero_right] using hz
      rw [hn]
      dsimp only [R]
      linarith only [hRext]
    exact hMat t ht' _ hz'
  have hMatchLocal (t:ℝ) (ht:t∈Icc t₀ (t₀+P)) (x:Plane) (hx:x∈Metric.ball (b t₀) (4*R)):
      StreamTestDerivatives.streamTest Pe (t,x)=V t x:=by
    have hx':x∈Metric.closedBall (b t₀) (8*R):=
      Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.ball_subset_closedBall hx)
    exact (hMatch (t,x) (hTN t (htGlobal t ht) x ((hWindow t ht).1 hx')) (htGlobal t ht)).1
  have hCurlLocal (t:ℝ) (ht:t∈Icc t₀ (t₀+P)) (x:Plane) (hx:x∈Metric.ball (b t₀) (4*R)):
      PlanarConvection.curlMap (fderiv ℝ (V t) x)=0:=by
    have hx':x∈Metric.closedBall (b t₀) (8*R):=
      Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.ball_subset_closedBall hx)
    exact hCurlClosed t (htGlobal t ht) x
      (Metric.closedBall_subset_ball (by linarith only [hRext]:Rext/2<Rext) ((hWindow t ht).1 hx'))
  obtain ⟨T,hT,hExact,hTP,v,hv,hvEq,g,c,hS,hg,hc,hgD,hg0,hc0,hsPeₗ,hPeₗ,hGPeₗ,hHPeₗ,he,hCD,hODE,
      hGood,hMoving,hGraphSum,hTag,hArray,hZSum,hQC,hQCap,hDI,hEnergy⟩:=
    WienerInheritedRestartC1.exists_representation hρ hrκ hκq g₀ hgReal hgHigh ht₀.1 hP hPend
      hR hA hM hη hηR hε hStop0 hStopCap hgInit hK hSmax hRemaining hSpeed hAbsorb
      hflow htransport hgAE hμ hB (fun t ht=>hPB t) (fun t ht=>hPs t)
      hPD.continuousOn hPH.continuousOn hU
      (hVC.mono (fun p hp=>⟨htGlobal p.1 hp.1,hp.2⟩)) hV hG hMatchLocal hCurlLocal hDiv hCurl
      (fun t ht x hx=>hTube t ⟨ht₀.1.trans_lt ht.1,ht.2.trans_le hPend⟩ x
        (hBig t (Ioo_subset_Icc_self ht) x hx))
      (fun t ht x hx=>hBound t (htGlobal t ht) x (hBig t ht x hx))
      hUbound (fun t ht x hx=>(hWindow t ht).2 x hx)
      (fun t ht x hx=>hfield t (htGlobal t ht) x
        (hBig t ht x (Metric.closedBall_subset_closedBall (by linarith only [hR]:R≤8*R) hx)))
      hMatLocal hBudgetLocal
  let S:=min T Smax
  let d:=η^2*S
  have hd:0<d:=mul_pos hηsq hS
  have hEnd:t₀+d≤H:=by
    have hs:S≤Smax:=min_le_right _ _
    have hh:=mul_le_mul_of_nonneg_left hs hηsq.le
    have hc:η^2*Smax=H-t₀:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
    dsimp only [d]
    linarith only [hh,hc]
  refine ⟨d,hd,hEnd,?_⟩
  intro t ht
  let s:=(t-t₀)/η^2
  have hs:s∈Icc (0:ℝ) S:=by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hηsq.le,(div_le_iff₀ hηsq).mpr ?_⟩
    change t-t₀≤S*η^2
    dsimp only [d] at ht
    nlinarith only [ht.2]
  have hClock:t₀+η^2*s=t:=by dsimp only [s];rw [mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')];ring
  have hFast:t₀/η^2+s=t/η^2:=by
    dsimp only [s]
    ring
  have htG:t∈Icc (0:ℝ) H:=⟨ht₀.1.trans ht.1,ht.2.trans hEnd⟩
  let β:=κstar-Λ*t
  have hβ:β=κ-(Λ*η^2)*s:=by dsimp only [β,κ];rw [←hClock];ring
  have hrβ:ρ≤β:=hrk.le.trans (hRange t htG)
  have hGraphNow:=hGraphSum s hs
  rw [←hβ] at hGraphNow
  have hCapNow:wienerNorm β 1 (coefficients (weight ρ 1) (g s))≤Jgraph*η^2:=
    hGraphNow.2.le.trans (mul_le_mul_of_nonneg_right hGraph hηsq.le)
  obtain ⟨G,hGcoeff,hGdown,hGnorm,hGreal,hGhigh,hGdensity⟩:=WienerAvailableRadiusState.exists_state
    hρ.le hrβ (g s) (hGood s hs).1 (hGood s hs).2.1 hGraphNow.1 hCapNow hMsmall
  have hOffset:t-t₀∈Icc (0:ℝ) (η^2*S):=⟨sub_nonneg.mpr ht.1,by dsimp only [d] at ht;linarith only [ht.2]⟩
  have hTagNow:=hTag (t-t₀) hOffset
  have hAdd:t₀+(t-t₀)=t:=by ring
  rw [hAdd] at hTagNow
  have hBase:μ t=ᵐ[volume] initialDensity hρ.le η (c s) (g s):=by
    filter_upwards [hTagNow.1] with x hx
    rw [hx]
    simp only [WienerPhysicalDensityFlow.density,initialDensity,one_mul]
    rfl
  have hCenter:MaterialDiskForcingTime.firstMoment μ t=c s:=hTagNow.2.2.2
  have hProfile:μ t=ᵐ[volume] initialDensity (hρ.le.trans hrβ) η
      (MaterialDiskForcingTime.firstMoment μ t) G:=by
    rw [hCenter,hGdensity η (c s)]
    exact hBase
  refine ⟨hρ.le.trans hrβ,G,hGnorm,hGreal,hGhigh,hProfile,?_⟩
  have hGrow: wienerNorm β 1 (WienerIntrinsicProfile.corrected η ε V μ (t/η^2))≤
      wienerNorm κ 1 (MaterialCorrectedDynamics.state ρ η ε g (fun t=>V (t₀+t)) (fun t=>μ (t₀+t)) 0)+C*η^4*s:=by
    have hh:=(hEnergy 0 ⟨le_rfl,hS.le⟩ s hs).2
    simpa only [mul_zero,sub_zero,hArray s hs,hFast,←hβ] using hh
  have hQStart:wienerNorm κ 1 (MaterialCorrectedDynamics.state ρ η ε g
      (fun t=>V (t₀+t)) (fun t=>μ (t₀+t)) 0)≤Q₀+L*t₀:=by
    rw [hArray 0 ⟨le_rfl,hS.le⟩,add_zero]
    exact hQ₀
  have hCost:C*η^4*s=L*(t-t₀):=by
    dsimp only [s,L]
    field_simp [pow_ne_zero 2 hη.ne']
  change wienerNorm β 1 (WienerIntrinsicProfile.corrected η ε V μ (t/η^2))≤Q₀+L*t
  nlinarith only [hGrow,hQStart,hCost]

end EulerLean.Patch.WienerAdmissibleExtensionC1
