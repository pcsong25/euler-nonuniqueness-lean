import EulerLean.Patch.WienerAdmissiblePath
import EulerLean.Patch.WienerUniformPastTime
import EulerLean.Patch.MaterialRestartTubeBounds
import EulerLean.Patch.WienerUniformRestartAt
import EulerLean.Patch.WienerCenterTimeRegularity

/-!
# Actual past-restart germs of the same material profile

Source PDF26/86--87. Pointwise admissibility gives an actual radial
carrier. The original RLF derives the center continuity and compact
physical exterior windows. A uniform constructor horizon chooses a past
restart that covers each interior target. ONE actual restart then gives
local C1 and the ORIGINAL coefficient and center equations. Its physical
coefficients and center are identified with the same original tag before
any regularity is transferred. No local-growth bound is asserted for the
global analytic strip, and no material derivative or energy law is input.
-/

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleGerm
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
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    (hTube:∀s∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ s) Rext,(s,x)∈U)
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
  obtain ⟨_,δ,hδ,Ubound,hUbound,hWindows⟩:=MaterialRestartTubeBounds.of_carried_transport
    hRext (by positivity:0≤2*η) hflow htransport h1 hTop hmass hCarrier hV.continuousOn hTube
  obtain ⟨a,ha,P,hP,hPδ,hEnd,hPast⟩:=WienerUniformPastTime.exists_past (ε:=ε) ht hρ hrk hδ
    (by positivity:0<R/4) hA hUbound hη hStop
  have haH:a∈Icc (0:ℝ) H:=⟨ha.1,ha.2.le.trans ht.2.le⟩
  have htGlobal (s:ℝ) (hs:s∈Icc a (a+P)):s∈Icc (0:ℝ) H:=⟨ha.1.trans hs.1,hs.2.trans hEnd⟩
  have hWindow (s:ℝ) (hs:s∈Icc a (a+P)):
      Metric.closedBall (b a) (8*R)⊆Metric.closedBall (b s) (Rext/2) ∧
      ∀x∈Metric.closedBall (b a) (8*R),(s,x)∈U ∧ ‖V s x‖≤Ubound:=by
    have hdist:dist s a≤δ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,hPδ]
    have hh:=hWindows a haH s (htGlobal s hs) hdist
    simpa only [b,R,TransportMoment.centroid,MaterialDiskForcingTime.firstMoment,
      Function.uncurry_apply_pair,show 8*(Rext/32)=Rext/4 by ring] using hh
  have hBig (s:ℝ) (hs:s∈Icc a (a+P)) (x:Plane) (hx:x∈Metric.closedBall (b a) (8*R)):
      x∈Metric.closedBall (b s) Rext:=
    Metric.closedBall_subset_closedBall (by linarith only [hRext]:Rext/2≤Rext) ((hWindow s hs).1 hx)
  obtain ⟨hκ,G,hGN,hGR,hGH,hProf,_⟩:=hAd a haH
  have hrκ:ρ<κstar-Λ*a:=hrk.trans_le (hRange a haH)
  have hκq:κstar-Λ*a≤1/4:=by linarith only [mul_nonneg hΛ ha.1,hκstar]
  obtain ⟨T,hT,hExact,hTP,v,hv,hvEq,hStrip,g,c,hgD,hg,hc,hg0,hc0,hGood,hMoving,hCD,hODE,
      Pe,N,hPe,hcPe,hN,hNU,hTN,heA,_,_,_,_,_,hTag⟩:=
    WienerUniformRestartAt.exists_representation hρ hrκ hκq G hGR hGH ha.1 hP hEnd hR hA hη hηR hε
      hStop hStopCap (hGN.trans hInitial) hflow htransport hProf hμ hU hV hDiv hCurl
      (fun s hs x hx=>((hWindow s hs).2 x hx).1)
      (fun s hs x hx=>hBound s (htGlobal s hs) x (hBig s hs x hx))
      hUbound (fun s hs x hx=>((hWindow s hs).2 x hx).2)
      (fun s hs x hx=>hfield s (htGlobal s hs) x
        (hBig s hs x (Metric.closedBall_subset_closedBall (by linarith only [hR]:R≤8*R) hx)))
  have hLocalCenter:=WienerCenterTimeRegularity.contDiffOn_original_center (g:=g) (c:=c)
    (V:=fun τ=>V (a+τ)) hρ hT.le hη
    hg.continuousOn hc.continuousOn (fun s hs=>(hGood s hs).2.2.1)
    (fun s hs=>(hGood s hs).1) (fun s hs=>(hGood s hs).2.1) hPe hcPe
    (fun s hs x hx=>heA (hTN s hs x hx)) hCD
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
  exact ⟨(WienerIntrinsicProfile.modes_eq hη hRep).symm,
    by simpa only [MaterialDiskForcingTime.firstMoment,mul_div_cancel_left₀ _ (pow_ne_zero 2 hη.ne')]
      using hTagNow.2.2.2.symm,hCD s hs,hODE s hs⟩

end EulerLean.Patch.WienerAdmissibleGerm
