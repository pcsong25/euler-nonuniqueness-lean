import EulerLean.Patch.WienerAdmissiblePath
import EulerLean.Patch.WienerUniformPastTime
import EulerLean.Patch.MaterialRestartTubeBounds
import EulerLean.Patch.WienerUniformRestartAtC0
import EulerLean.Patch.WienerCenterTimeRegularityC0
import EulerLean.Patch.WienerExteriorMatchingC0
import EulerLean.Patch.ExteriorTaylorGerm

/-!
# Actual C0 exterior germs of the same material profile

Source PDF pp.26, 86--87. Pointwise literal admissibility first gives the
actual tag carrier. Original RLF transport derives centroid continuity,
a common physical speed and restart windows. Closed field continuity,
smooth spatial slices and actual spatial Jacobian continuity construct
ONE compact scalar exterior, before the past restart and its contour.

The genuine uniform C0 constructor identifies the contour with the SAME
original transported tag. Its actual core-mean continuity proves center
C1. Actual closed two-eta matching gives BOTH weighted integrabilities
before identifying the literal original exterior mean; genuine spatial
germ equality transfers the literal Taylor forcing. The conclusion is
exactly the old admissible-germ conclusion, including both original-field
equations, original eta-squared clock and intrinsic coefficients.

No temporal infinity, material derivative, supplied contour, mean law,
forcing jet or energy certificate is assumed. This local germ uses honest
whole-interval admissibility; it does not prove admissibility itself.
-/

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleGermC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem exists_germ {H η ε κstar Λ M Q₀ L ρ κmin Rext A eStop t:ℝ}
    (ht:t∈Ioo (0:ℝ) H) (hη:0<η) (hε:ε≠0) (hκstar:κstar≤1/4) (hΛ:0≤Λ)
    (hρ:0<ρ) (hrk:ρ<κmin) (hRext:0<Rext) (hA:0≤A)
    (hStop:0<eStop) (hStopCap:eStop≤min ((Rext/32)/64) (1/1024:ℝ))
    (hInitial:M≤eStop/8) (hηR:η≤(Rext/32)/16)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {V:ℝ→Plane→Plane}
    (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    (hSlice:∀s∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V s)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ s) Rext))
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (MaterialDiskForcingTime.firstMoment μ p.1) Rext})
    (hDivClosed:∀s∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ s) Rext,
      LinearMap.trace ℝ Plane (fderiv ℝ (V s) x).toLinearMap=0)
    (hCurlClosed:∀s∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ s) Rext,
      PlanarConvection.curlMap (fderiv ℝ (V s) x)=0)
    (hBound:∀s∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ s) Rext,
      ‖fderiv ℝ (V s) x‖≤A)
    (hfield:∀s∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ s) Rext,
      u s x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ s) x+V s x)
    (hRange:∀s∈Icc (0:ℝ) H,κmin≤κstar-Λ*s)
    (hAd:∀s∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ M Q₀ L V μ s):
    ∃a≥0,∃T>0,(t-a)/η^2∈Ioo (0:ℝ) T ∧ a+η^2*T≤H ∧
      ∃g:ℝ→E,∃c:ℝ→Plane,ContDiffOn ℝ 1 g (Ioo 0 T) ∧ ContDiffOn ℝ 1 c (Ioo 0 T) ∧
      ∀s∈Ioo (0:ℝ) T,
        coefficients (weight ρ 1) (g s)=WienerIntrinsicProfile.modes η (μ (a+η^2*s)) ∧
        c s=MaterialDiskForcingTime.firstMoment μ (a+η^2*s) ∧
        HasDerivAt c (η • RadialExteriorOperator.mean η (V (a+η^2*s)) (c s)
          (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s ∧
        ∀m:ℤ,HasDerivAt (fun z=>coefficients (weight ρ 1) (g z) m)
          (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
            ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
            WienerSourceNormalRate.forcing hρ.le η (V (a+η^2*s)) (c s) (g s) m else 0) s:=by
  classical
  let b:=MaterialDiskForcingTime.firstMoment μ
  let R:=Rext/32
  have hR:0<R:=by dsimp only [R];positivity
  have hηsq:0<η^2:=sq_pos_of_pos hη
  have hSmall:M≤1/64:=by
    have hs:=hStopCap.trans (min_le_right _ _)
    linarith only [hInitial,hs]
  have hCarrier:∀s∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (b s) (2*η)→μ s x=0:=by
    intro s hs
    obtain ⟨hσ,G,hGN,_,_,hProf,_⟩:=hAd s hs
    have hp:=initialDensity_properties hσ hη (b s) G (hGN.trans hSmall)
    filter_upwards [hProf] with x hx
    exact fun hout=>hx.trans (hp.2.2.2 x hout)
  obtain ⟨hb₀,δ,hδ,Ubound,hUbound,hWindows⟩:=MaterialRestartTubeBounds.of_carried_transport
    hRext (by positivity:0≤2*η) hflow htransport h1 hTop hmass hCarrier hVC
      (fun s hs x _=>⟨hs,mem_univ x⟩)
  have hb:ContinuousOn b (Icc (0:ℝ) H):=hb₀
  have hVCtube:ContinuousOn (Function.uncurry V)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (b p.1) Rext}:=
    hVC.mono (fun p hp=>⟨hp.1,mem_univ p.2⟩)
  obtain ⟨Pe,N,B,hPC,hPs,hPD,hPH,hPS,hB,hPB,hN,hTN,hNU,hMatch⟩:=
    CompactMatchingStreamC0.exists_compact_stream (ht.1.trans ht.2).le hRext
      (by linarith only [hRext]:Rext/2<Rext) hb hVCtube hSlice hJ hDivClosed
  obtain ⟨a,ha,P,hP,hPδ,hEnd,hPast⟩:=WienerUniformPastTime.exists_past (ε:=ε) ht hρ hrk hδ
    (by positivity:0<R/4) hA hUbound hη hStop
  have haH:a∈Icc (0:ℝ) H:=⟨ha.1,ha.2.le.trans ht.2.le⟩
  have htGlobal (s:ℝ) (hs:s∈Icc a (a+P)):s∈Icc (0:ℝ) H:=⟨ha.1.trans hs.1,hs.2.trans hEnd⟩
  have hWindow (s:ℝ) (hs:s∈Icc a (a+P)):
      Metric.closedBall (b a) (8*R)⊆Metric.closedBall (b s) (Rext/2) ∧
      ∀x∈Metric.closedBall (b a) (8*R),‖V s x‖≤Ubound:=by
    have hdist:dist s a≤δ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,hPδ]
    have hh:=hWindows a haH s (htGlobal s hs) hdist
    constructor
    · simpa only [b,R,TransportMoment.centroid,MaterialDiskForcingTime.firstMoment,
        show 8*(Rext/32)=Rext/4 by ring] using hh.1
    · intro x hx
      exact (hh.2 x (by simpa only [b,R,TransportMoment.centroid,MaterialDiskForcingTime.firstMoment,
        show 8*(Rext/32)=Rext/4 by ring] using hx)).2
  have hBig (s:ℝ) (hs:s∈Icc a (a+P)) (x:Plane) (hx:x∈Metric.closedBall (b a) (8*R)):
      x∈Metric.closedBall (b s) Rext:=
    Metric.closedBall_subset_closedBall (by linarith only [hRext]:Rext/2≤Rext) ((hWindow s hs).1 hx)
  obtain ⟨hκ,G,hGN,hGR,hGH,hProf,_⟩:=hAd a haH
  have hrκ:ρ<κstar-Λ*a:=hrk.trans_le (hRange a haH)
  have hκq:κstar-Λ*a≤1/4:=by linarith only [mul_nonneg hΛ ha.1,hκstar]
  have hMatchLocal (τ:ℝ) (hτ:τ∈Icc a (a+P)) (x:Plane) (hx:x∈Metric.ball (b a) (4*R)):
      StreamTestDerivatives.streamTest Pe (τ,x)=V τ x ∧
      fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (τ,y)) x=fderiv ℝ (V τ) x:=by
    have hx':x∈Metric.closedBall (b a) (8*R):=
      Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.ball_subset_closedBall hx)
    exact hMatch (τ,x) (hTN τ (htGlobal τ hτ) x ((hWindow τ hτ).1 hx')) (htGlobal τ hτ)
  obtain ⟨T,hT,hExact,hTP,v,hv,hvEq,hStrip,g,c,hgD,hg,hc,hg0,hc0,hGood,hMoving,hCD,hODE,
      _,_,_,_,_,hTag⟩:=
    WienerUniformRestartAtC0.exists_representation hρ hrκ hκq G hGR hGH ha.1 hP hEnd hR hA hη hηR hε
      hStop hStopCap (hGN.trans hInitial) hflow htransport hProf hμ hB
      (fun τ hτ=>hPB τ) (fun τ hτ=>hPs τ) hPD.continuousOn hPH.continuousOn
      (fun τ hτ x hx=>by
        rw [(hMatchLocal τ hτ x hx).2]
        have hx':x∈Metric.closedBall (b a) (8*R):=
          Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.ball_subset_closedBall hx)
        exact hCurlClosed τ (htGlobal τ hτ) x
          (Metric.closedBall_subset_ball (by linarith only [hRext]:Rext/2<Rext) ((hWindow τ hτ).1 hx')))
      (fun τ hτ x hx=>by
        rw [(hMatchLocal τ hτ x hx).2]
        exact hBound τ (htGlobal τ hτ) x (hBig τ hτ x
          (Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.ball_subset_closedBall hx))))
      hUbound (fun τ hτ x hx=>by
        have hx':x∈Metric.ball (b a) (4*R):=
          Metric.closedBall_subset_ball (by linarith only [hR]:R/4<4*R) hx
        rw [(hMatchLocal τ hτ x hx').1]
        exact (hWindow τ hτ).2 x (Metric.closedBall_subset_closedBall (by linarith only [hR]) hx))
      (fun τ hτ x hx=>by
        rw [(hMatchLocal τ hτ x (Metric.closedBall_subset_ball (by linarith only [hR]:R<4*R) hx)).1]
        exact hfield τ (htGlobal τ hτ) x
          (hBig τ hτ x (Metric.closedBall_subset_closedBall (by linarith only [hR]) hx)))
  have hLocalCenter:=WienerCenterTimeRegularityC0.contDiffOn_center (g:=g) (c:=c) (Pe:=fun p=>Pe (a+p.1,p.2))
    hρ hT.le hη hg.continuousOn hc.continuousOn
    (fun s hs=>(hGood s hs).2.2.1) (fun s hs=>(hGood s hs).1)
    (fun s hs=>(hGood s hs).2.1) hB (fun τ hτ=>hPB (a+τ))
    (fun τ hτ=>hPs (a+τ))
    (hPD.comp (by fun_prop : Continuous (fun p:ℝ×Plane=>(a+p.1,p.2)))).continuousOn
    (hPH.comp (by fun_prop : Continuous (fun p:ℝ×Plane=>(a+p.1,p.2)))).continuousOn hCD
  have hPastT: (t-a)/η^2∈Ioo (0:ℝ) T:=by
    have hh:=hPast (κstar-Λ*a) T (hRange a haH) hExact
    exact ⟨hh.1,hh.2.trans_le (min_le_left _ _)⟩
  refine ⟨a,ha.1,T,hT,hPastT,by linarith only [hTP,hEnd],g,c,hgD,hLocalCenter.1,?_⟩
  intro s hs
  have hτ:η^2*s∈Icc (0:ℝ) (η^2*T):=⟨mul_nonneg hηsq.le hs.1.le,
    mul_le_mul_of_nonneg_left hs.2.le hηsq.le⟩
  have hTagNow:=hTag (η^2*s) hτ
  have hRep:WienerIntrinsicProfile.Represents η (μ (a+η^2*s)) ρ (c s) (g s):=by
    refine ⟨hρ.le,((hGood s (Ioo_subset_Icc_self hs)).2.2.1).trans (by norm_num),
      (hGood s (Ioo_subset_Icc_self hs)).2.1,(hGood s (Ioo_subset_Icc_self hs)).1,?_⟩
    filter_upwards [hTagNow.1] with x hx
    simpa only [WienerPhysicalDensityFlow.density,mul_div_cancel_left₀ _ (pow_ne_zero 2 hη.ne'),one_mul]
      using hx
  have hTime:a+η^2*s∈Icc a (a+P):=by
    constructor
    · linarith only [hτ.1]
    · linarith only [hτ.2,hTP]
  have hSmallg:‖g s‖≤1/64:=((hGood s (Ioo_subset_Icc_self hs)).2.2.1).trans (by norm_num)
  have hCenterNear:‖c s-b a‖<R/4:=(hGood s (Ioo_subset_Icc_self hs)).2.2.2.2
  have hBall:∀x∈Metric.closedBall (c s) (2*η),x∈Metric.ball (b a) (4*R):=by
    intro x hx
    rw [Metric.mem_ball,dist_eq_norm]
    have hx':‖x-c s‖≤2*η:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    calc
      ‖x-b a‖=‖(x-c s)+(c s-b a)‖:=by rw [sub_add_sub_cancel]
      _≤‖x-c s‖+‖c s-b a‖:=norm_add_le _ _
      _<4*R:=by change η≤R/16 at hηR;linarith only [hx',hCenterNear,hηR,hR]
  have hMean:RadialExteriorOperator.mean η (V (a+η^2*s)) (c s)
      (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))=
        WienerCoreIntervalField.mean hρ.le η (fun p=>Pe (a+p.1,p.2)) g c s:=
    (WienerExteriorMatchingC0.mean_eq hρ.le hη g c hSmallg (hPs (a+η^2*s))
      (V:=fun τ=>V (a+τ)) (fun x hx=>(hMatchLocal _ hTime x (hBall x hx)).1)).2.2
  have hCenterJet:HasDerivAt c (η • RadialExteriorOperator.mean η (V (a+η^2*s)) (c s)
      (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s:=by
    rw [hMean]
    exact hCD s hs
  have hGerm:(fun x=>StreamTestDerivatives.streamTest (fun p=>Pe (a+p.1,p.2)) (η^2*s,x))
      =ᶠ[𝓝 (c s)] V (a+η^2*s):=by
    have hMem:c s∈Metric.ball (b a) (4*R):=hBall _ (Metric.mem_closedBall_self (by positivity))
    filter_upwards [Metric.isOpen_ball.mem_nhds hMem] with x hx
    exact (hMatchLocal _ hTime x hx).1
  have hCoefficientJet:=hODE s hs
  rw [ExteriorTaylorGerm.forcing_eq hρ.le hGerm η (g s)] at hCoefficientJet
  exact ⟨(WienerIntrinsicProfile.modes_eq hη hRep).symm,
    by simpa only [MaterialDiskForcingTime.firstMoment,mul_div_cancel_left₀ _ (pow_ne_zero 2 hη.ne')]
      using hTagNow.2.2.2.symm,hCenterJet,hCoefficientJet⟩

end EulerLean.Patch.WienerAdmissibleGermC1
