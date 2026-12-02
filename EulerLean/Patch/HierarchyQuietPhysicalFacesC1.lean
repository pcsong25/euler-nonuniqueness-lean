import EulerLean.Patch.HierarchyQuietNonUContinuationC1
import EulerLean.Patch.HierarchyQuietInitialUnstableFacesC1

/-!
# Actual physical-time quiet shooting faces with all other stops removed

Source pp.33--35,68--69. Fixed numeric Ccap and c retain ONE SAME technical
witness globally before Cvar=2*C/BRef/L, and the SAME selected-L generic
quiet capability precedes the entire actual faces output. ONE L precedes
all finite cutoffs and actual histories. The ENTIRE
proved non-U continuation conclusion and all its margins are retained.
For the SAME canonical Euler family, only genuine TagData/PrefixData
outputs are supplied. Both face conclusions concern its literal global
physical-time unstable observable and have EXACT finite-box types.

At a positive U-box contact, actual non-U continuation supplies strict
core/macro/variance and genuine source-box INTERIOR room. Actual finite
monitor continuity produces a slightly LONGER prefix with the weak
non-U/chart guards. The narrower U-box bound is never assumed in that
future portion. The existing normalized interior face theorem therefore
applies at a TRUE interior query. The initial face uses the genuine
positive initial non-U prefix instead. Original current probability,
centroid localization, physical radius2d, first moments and normalization
are derived before the original face producers are invoked.

Genuine positive inverse-clock differentiation and equality on actual
open/right neighborhoods transfer the original normalized jets to the
literal physical global observable. No endpoint ordinary derivative,
phase continuity/retuning, age reset, supplied extension/face/jet or
quiet selection is assumed. The original unit history, representatives
and canonical full-history reference remain unchanged. The final
no-retraction selection is a separate actual application.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietPhysicalFacesC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

theorem exists_constants_with_allowance_and_gap {q Cfr Ccap c : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hCap:HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda≤Ccap)
    (hc : 0<c) (hcmax : c≤1/4)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    HierarchyQuietConcentrationC1.TechnicalData r Ccap η₀ C ∧
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,Scales.eta q L n<r/2) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ r C ∧
      ∀{N:ℕ}{hq1:1<q}
      {e:∀p:Parameters q L BRef N,LagrangianEulerEvolution q hq1 (initial q L BRef p)},
      TagData e → QuietHierarchyInitialCarrier.PrefixData e δ →
      (∀p:Parameters q L BRef N,∀H:ℝ,0≤H→H≤1→
      (∀t∈Icc (0:ℝ) H,∀n:Fin (N+1),|unstable e p t n|≤BRef*Scales.ReferenceBox.width q L n)→
      ∀t∈Icc (0:ℝ) H,∀n:Fin (N+1),
        let μ:=QuietHierarchyInitialCarrier.tag e p n
        let μ0:=QuietHierarchyInitialCarrier.initialTag q L BRef p n
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e p).vorticity s))
        let Z:=TransportedCanonicalReference.reference 1 (e p).vorticity
        let axes:=CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j t)))
        axes∈interior SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (centers μ) t<Scales.d q L n*(r/2) ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (fun _ s=>Z s+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2) ∧
      (∀(p:Parameters q L BRef N)(t:ℝ),t∈Ioo (0:ℝ) 1→
        (∀s∈Icc (0:ℝ) t,unstable e p s∈OutwardBoxFirstExit.box
          (fun n:Fin (N+1)=>BRef*Scales.ReferenceBox.width q L n))→
        ∀(n:Fin (N+1))(sign:ℝ),(sign=1∨sign=-1)→
          unstable e p t n=sign*(BRef*Scales.ReferenceBox.width q L n)→
          ∃v:ℝ,HasDerivAt (fun s=>unstable e p s n) v t ∧ 0<sign*v) ∧
      ∀(p:Parameters q L BRef N)(n:Fin (N+1))(sign:ℝ),(sign=1∨sign=-1)→
        p.val n=sign*(BRef*Scales.ReferenceBox.width q L n)→
        ∃v:ℝ,HasDerivWithinAt (fun s=>unstable e p s n) v (Ici 0) 0 ∧ 0<sign*v :=by
  dsimp only
  classical
  obtain ⟨η0,hη0,hη01,C,hC,hTechnical,hAll⟩:=
    HierarchyQuietNonUContinuationC1.exists_constants_with_allowance_and_gap
      hq hCfr hCap hc hcmax ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,hTechnical,?_⟩
  intro L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,hNonU⟩:=hAll L0
  refine ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,?_⟩
  intro N hq1 e he hPrefix
  have hNonU:=hNonU he hPrefix
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*C)
  let μ:=fun p:Parameters q L B N=>QuietHierarchyInitialCarrier.tag e p
  let μ0:=fun p:Parameters q L B N=>QuietHierarchyInitialCarrier.initialTag q L B p
  let F:=fun p:Parameters q L B N=>IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e p).vorticity s))
  let Z:=fun p:Parameters q L B N=>TransportedCanonicalReference.reference 1 (e p).vorticity
  let core:=fun (p:Parameters q L B N)(n:Fin (N+1))=>
    SourceSupportRadiusContinuity.rawRadius (μ0 p n) (F p) (centers (μ p n))
  let macroRadius:=fun (p:Parameters q L B N)(n:Fin (N+1))=>
    SourceSupportRadiusContinuity.rawRadius (μ0 p n) (F p) (fun _ s=>Z p s+(Scales.R L n:Plane))
  let axes:=fun (p:Parameters q L B N)(n:Fin (N+1)) t=>CenteredChart.axesCLM
    (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ p n j t)))
  let vs:=fun (p:Parameters q L B N)(n:Fin (N+1)) t=>∑j:Fin 4,variance (μ p n j t)
  let Weak:=fun (p:Parameters q L B N) t=>∀n:Fin (N+1),
    axes p n t∈SourceQuietChartClosure.sourceBox ∧ core p n t≤Scales.d q L n*(r/2) ∧
    macroRadius p n t≤δ*Scales.R L n ∧ vs p n t≤8*C*(Scales.a q L n)^2
  let Strict:=fun (p:Parameters q L B N) t=>∀n:Fin (N+1),
    axes p n t∈interior SourceQuietChartClosure.sourceBox ∧ core p n t<Scales.d q L n*(r/2) ∧
    macroRadius p n t<δ*Scales.R L n ∧ vs p n t<8*C*(Scales.a q L n)^2
  have hData (p:Parameters q L B N):=QuietHierarchyFiniteTagDataC1.properties he hPrefix p
  have hRegular (p:Parameters q L B N)(n:Fin (N+1)):
      ContinuousOn (core p n) (Icc (0:ℝ) 1) ∧ ContinuousOn (macroRadius p n) (Icc (0:ℝ) 1) ∧
      ContinuousOn (vs p n) (Icc (0:ℝ) 1) ∧ ContinuousOn (axes p n) (Icc (0:ℝ) 1) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,core p n t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ p n j t)) R→μ p n j t x=0) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,macroRadius p n t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z p t+(Scales.R L n:Plane)) R→μ p n j t x=0) ∧
      ∀t∈Icc (0:ℝ) 1,∀j,center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ p n j t))=
        (Scales.d q L n)⁻¹ • center (μ p n j t):=by
    obtain ⟨hflow,hΩtr,hΩ1,hΩTop,_,htr,hTags,_⟩:=hData p
    have hn:((n:ℕ)≤N):=Nat.le_of_lt_succ n.isLt
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L n)
      hflow hΩtr hΩ1 hΩTop (μ p n) (μ0 p n) (htr n)
      (fun j=>(hTags n hn j).1) (fun j=>(hTags n hn j).2.1)
      (fun j=>(hTags n hn j).2.2.1) (fun j=>(hTags n hn j).2.2.2.1)
      (fun j=>(hTags n hn j).2.2.2.2.1) (fun j=>(hTags n hn j).2.2.2.2.2) (Scales.R L n:Plane)
    dsimp only at hh
    obtain ⟨_,_,hCore,hMacro,hCI,hMI,_,hVar,hMom,hY,_,_,_,_⟩:=hh
    exact ⟨hCore,hMacro,hVar,CenteredChart.axesCLM.continuous.comp_continuousOn hY,hCI,hMI,
      fun t ht j=>(hMom t ht j).2.2⟩
  have hAxEq (p:Parameters q L B N)(n:Fin (N+1))(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      axes p n t=CenteredChart.axesCLM (normalizedCenters e p t n):=by
    apply congrArg CenteredChart.axesCLM
    funext j
    have hh:=(hRegular p n).2.2.2.2.2.2 t ht j
    simpa only [μ,B,QuietHierarchyInitialCarrier.tag,dif_pos (Nat.le_of_lt_succ n.isLt),radii,
      normalizedCenters,CorrectedEnergyStatic.center,Fin.eta] using hh
  have hNear (p:Parameters q L B N)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(hStrict:Strict p t):
      ∀ᶠs in 𝓝[Icc (0:ℝ) 1] t,Weak p s:=by
    apply Filter.eventually_all.mpr
    intro n
    have ha:=((hRegular p n).2.2.2.1 t ht).eventually
      (mem_interior_iff_mem_nhds.mp (hStrict n).1)
    have hc:=((hRegular p n).1 t ht).eventually (gt_mem_nhds (hStrict n).2.1)
    have hm:=((hRegular p n).2.1 t ht).eventually (gt_mem_nhds (hStrict n).2.2.1)
    have hv:=((hRegular p n).2.2.1 t ht).eventually (gt_mem_nhds (hStrict n).2.2.2)
    filter_upwards [ha,hc,hm,hv] with s ha hc hm hv
    exact ⟨ha,hc.le,hm.le,hv.le⟩
  have hExtend (p:Parameters q L B N)(t:ℝ)(ht:t∈Ioo (0:ℝ) 1)
      (hStay:∀s∈Icc (0:ℝ) t,unstable e p s∈OutwardBoxFirstExit.box
        (fun n:Fin (N+1)=>B*Scales.ReferenceBox.width q L n)):
      ∃T:ℝ,t<T ∧ T≤1 ∧ ∀s∈Icc (0:ℝ) T,Weak p s:=by
    have hPast:∀s∈Icc (0:ℝ) t,Strict p s:=hNonU p t ht.1.le ht.2.le hStay
    obtain ⟨ε,hε,hLocal⟩:=Metric.mem_nhdsWithin_iff.mp
      (hNear p t (Ioo_subset_Icc_self ht) (hPast t ⟨ht.1.le,le_rfl⟩))
    let T:=min ((t+1)/2) (t+ε/2)
    have hT:t<T:=lt_min (by linarith only [ht.2]) (by linarith only [hε])
    have hT1:T≤1:=(min_le_left _ _).trans (by linarith only [ht.2])
    refine ⟨T,hT,hT1,?_⟩
    intro s hs
    by_cases hst:s≤t
    · intro n
      have hh:=hPast s ⟨hs.1,hst⟩ n
      exact ⟨interior_subset hh.1,hh.2.1.le,hh.2.2.1.le,hh.2.2.2.le⟩
    · apply hLocal
      refine ⟨?_,⟨hs.1,hs.2.trans hT1⟩⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hst))]
      have hh:=hs.2.trans (min_le_right _ _)
      linarith only [hh,hε]
  have hInitial:∀p:Parameters q L B N,∃T:ℝ,0<T ∧ T≤1 ∧ ∀s∈Icc (0:ℝ) T,Weak p s:=by
    obtain ⟨_,_,_,_,hTime1,hP⟩:=QuietHierarchyInitialNonUPrefixC1.exists_prefix
      (half_pos hr) hC hBox hHalf he hPrefix
    intro p
    obtain ⟨tp,htp,htptime,hAt⟩:=hP p
    refine ⟨tp,htp,htptime.trans hTime1,?_⟩
    intro t ht n
    have hh:=hAt t ht n
    have hRaw:core p n t<(r/2)*Scales.d q L n ∧ vs p n t<8*C*(Scales.a q L n)^2 ∧
        axes p n t∈interior SourceQuietChartClosure.sourceBox ∧
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
          (Z p t+(Scales.R L n:Plane)) (3*δ*Scales.R L n/4)→μ p n j t x=0:=by
      have hTag:μ p n=(fun j=>FiniteDiskEulerContinuity.tag (e p) (Scales.a q L n)
        (QuietHierarchyEulerParameterFamily.centers q L B p (n,j))):=by
        funext j
        simp only [μ,B,QuietHierarchyInitialCarrier.tag,dif_pos (Nat.le_of_lt_succ n.isLt),Fin.eta]
      have hInit:μ0 p n=(fun j=>TranslatedDiskLp.density (Scales.a q L n)
        (QuietHierarchyEulerParameterFamily.centers q L B p (n,j))):=by
        funext j
        simp only [μ0,B,QuietHierarchyInitialCarrier.initialTag,dif_pos (Nat.le_of_lt_succ n.isLt),Fin.eta]
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [core,hTag,hInit,radii] using hh.1
      · simpa only [vs,hTag,radii] using hh.2.1
      · simpa only [axes,hTag,radii] using hh.2.2.1
      · intro j
        simpa only [Z,hTag,radii] using (hh.2.2.2.2 j).2
    have hMacro:macroRadius p n t≤3*δ*Scales.R L n/4:=((hRegular p n).2.2.2.2.2.1
      t ⟨ht.1,ht.2.trans (htptime.trans hTime1)⟩ _ (by have hRpos:=Scales.R_pos L n;positivity)).mpr hRaw.2.2.2
    exact ⟨interior_subset hRaw.2.2.1,by simpa only [mul_comm] using hRaw.1.le,
      hMacro.trans (by have hRpos:=Scales.R_pos L n;nlinarith only [hδ,hRpos]),hRaw.2.1.le⟩
  have hRun (p:Parameters q L B N)(T:ℝ)(hT:0<T)(hT1:T≤1)
      (hWeak:∀s∈Icc (0:ℝ) T,Weak p s)(n:Fin (N+1)):
      (∀t∈Ioo (0:ℝ) T,∀sign:ℝ,(sign=1∨sign=-1)→
        unstable e p t n=sign*(B*Scales.ReferenceBox.width q L n)→
        ∃v:ℝ,HasDerivAt (fun s=>unstable e p s n) v t ∧0<sign*v) ∧
      ∀sign:ℝ,(sign=1∨sign=-1)→p.val n=sign*(B*Scales.ReferenceBox.width q L n)→
        ∃v:ℝ,HasDerivWithinAt (fun s=>unstable e p s n) v (Ici 0) 0 ∧0<sign*v:=by
    obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hInit,htr,hTags,_⟩:=hData p
    let τ:=Scales.tau q L n
    let S:=T/τ
    have hτ:0<τ:=Scales.tau_pos q L n
    have hTime (k:ℕ)(s:ℝ)(hs:s∈Icc (0:ℝ) (T/Scales.tau q L k)):
        Scales.tau q L k*s∈Icc (0:ℝ) T:=
      ⟨mul_nonneg (Scales.tau_pos q L k).le hs.1,
        (mul_comm _ _).le.trans ((le_div_iff₀ (Scales.tau_pos q L k)).mp hs.2)⟩
    have hCarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z p t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ p k j t x=0:=by
      intro t ht k hk
      exact ((hRegular p ⟨k,Nat.lt_succ_of_le hk⟩).2.2.2.2.2.1 t ⟨ht.1,ht.2.trans hT1⟩ _
        (by have hRpos:=Scales.R_pos L k;positivity)).mp (hWeak t ht ⟨k,Nat.lt_succ_of_le hk⟩).2.2.1
    have hNow (k:ℕ)(hk:k≤N)(j:Fin 4)(t:ℝ)(ht:t∈Icc (0:ℝ) T):
        MemLp (μ p k j t) 1 volume ∧ MemLp (μ p k j t) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ p k j t x) ∧(∫x:Plane,μ p k j t x)=1:=by
      have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
      have hP:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht1)
        (htr k j t ht1) (memLp_one_iff_integrable.mp (hTags k hk j).1) (hTags k hk j).2.2.1
      exact ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k j)
          (hTags k hk j).1 t ht1).1,
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k j)
          (hTags k hk j).2.1 t ht1).1,hP.2.1,hP.2.2.trans (hTags k hk j).2.2.2.1⟩
    have hCenters (t:ℝ)(ht:t∈Icc (0:ℝ) T)(j:Fin 4):centers (μ p n) j t∈
        Metric.closedBall (Z p t+(Scales.R L n:Plane)) (δ*Scales.R L n):=
      (SourceProbabilityCentroidBall.centroid_mem_closedBall
        (hNow n (Nat.le_of_lt_succ n.isLt) j t ht).1
        (hNow n (Nat.le_of_lt_succ n.isLt) j t ht).2.1
        (hNow n (Nat.le_of_lt_succ n.isLt) j t ht).2.2.1
        (hNow n (Nat.le_of_lt_succ n.isLt) j t ht).2.2.2
        (by have hRpos:=Scales.R_pos L n;positivity)
        (hCarrier t ht n (Nat.le_of_lt_succ n.isLt) j)).2.2
    have hRadius (t:ℝ)(ht:t∈Icc (0:ℝ) T):∀j,
        ‖centers (μ p n) j t-Vortex.centroid (centers (μ p n) 0 t) (centers (μ p n) 1 t)
          (centers (μ p n) 2 t) (centers (μ p n) 3 t)‖≤2*Scales.d q L n:=by
      obtain ⟨_,_,hA,hU,hV,hξ,θ,hEq⟩:=SourceQuietChartPaths.coordinates (hWeak t ht n).1
      exact (SourceChartPhysicalRadiusC1.bound_at (Scales.d_pos q L n) (fun j=>μ p n j t)
        (fun j=>(hNow n (Nat.le_of_lt_succ n.isLt) j t ht).2.1)
        (fun _=>Z p t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
        (hCarrier t ht n (Nat.le_of_lt_succ n.isLt)) hA hU hV hξ hEq).2
    have hVariance (t:ℝ)(ht:t∈Icc (0:ℝ) T):vs p n t≤4*(2*C)*(Scales.a q L n)^2:=by
      simpa only [←mul_assoc,show (4:ℝ)*2=8 by norm_num] using (hWeak t ht n).2.2.2
    let ζ:=fun s=>axes p n (τ*s)
    have hζ:∀s∈Icc (0:ℝ) S,ζ s∈SourceQuietChartClosure.sourceBox:=fun s hs=>
      (hWeak _ (hTime n s hs) n).1
    obtain ⟨θ,hCoords⟩:=SourceQuietChartPaths.exists_phase ζ (Icc (0:ℝ) S) hζ
    let A:=fun s=>Intrinsic.A (ζ s).1.1 (ζ s).1.2
    let U:=fun s=>ContinuousUnstableObservable.value (ζ s).1
    let V:=fun s=>CanonicalQuietStopMonitorsC1.stableValue (ζ s).1
    let ξ:=fun s=>(ζ s).2
    have hChart (s:ℝ)(hs:s∈Icc (0:ℝ) S):CenteredChart.axesCLM
        (fun j=>centers (SourceNormalizationExteriorC1.components 0 τ (Scales.d q L n) (μ p n)) j s)=
        FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s)):=by
      simpa only [ζ,axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,
        SourceNormalizationJetsC1.time,zero_add] using (hCoords s hs).2.2.2.2
    have hSupp (s:ℝ)(hs:s∈Icc (0:ℝ) S)(j:Fin 4):∀ᵐx∂(volume:Measure Plane),
        x∉Metric.ball (centers (SourceNormalizationExteriorC1.components 0 τ (Scales.d q L n) (μ p n)) j s) r→
          SourceNormalizationExteriorC1.components 0 τ (Scales.d q L n) (μ p n) j s x=0:=by
      have ht:=hTime n s hs
      have hp:=((hRegular p n).2.2.2.2.1 _ ⟨ht.1,ht.2.trans hT1⟩ _
        (mul_nonneg (Scales.d_pos q L n).le (half_pos hr).le)).mp (hWeak _ ht n).2.1 j
      have hn:=(SourceCenteredCarrierScalingC1.properties (r:=r/2) (Scales.d_pos q L n)
        (hNow n (Nat.le_of_lt_succ n.isLt) j _ ht).2.1
        (hCarrier _ ht n (Nat.le_of_lt_succ n.isLt) j)).2.2.2.mp hp
      simp only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,
        SourceNormalizationJetsC1.time,zero_add]
      filter_upwards [hn] with x hx hout
      exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hr) hin))
    have hDisk (j:Fin 4):μ0 p n j=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
        ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration 1 (p.val n) 0 0 0 j):=
      Eventually.of_forall fun x=>by
        simp only [μ0,B,QuietHierarchyInitialCarrier.initialTag,dif_pos (Nat.le_of_lt_succ n.isLt),
          QuietHierarchyEulerParameterFamily.centers,TranslatedDiskLp.density,
          InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ))
      (M:=(eLpNorm (initial q L B p) 1 volume).toReal+
        (eLpNorm (initial q L B p) (ENNReal.ofReal 3) volume).toReal)
      zero_lt_one (by norm_num) hflow hΩtr hΩ1 hΩTop le_rfl
    have hZ:ContinuousOn (Z p) (Icc (0:ℝ) T):=hRef.1.continuous.continuousOn
    have hFlowT:=hflow.restrict hT.le hT1
    have hΩtrT:=hΩtr.restrict hT1
    have htrT (k:ℕ)(hk:k≤N)(j:Fin 4):Flow.ExactTransportOn T (μ p k j) (μ0 p k j) (e p).flow:=
      (htr k j).restrict hT1
    have hμT (k:ℕ)(hk:k≤N)(j:Fin 4):AEStronglyMeasurable (Function.uncurry (μ p k j))
        (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
      IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTags k hk j).2.2.2.2.2 hT1
    have hInitial:=HierarchyQuietInitialUnstableFacesC1.initial_faces hT hT1 hq hL8 hL2
      hδ hδmax (show 0≤2*C by linarith only [hC]) hr (hrmax.trans (by norm_num))
      (Nat.le_of_lt_succ n.isLt) (hMargin n) hFlowT hΩtrT hΩ1 hΩTop (μ p) (μ0 p) htrT
      (Eventually.of_forall fun x=>congrFun hInit x)
      (fun k hk j=>(hTags k hk j).1) (fun k hk j=>(hTags k hk j).2.1)
      (fun k hk j=>(hTags k hk j).2.2.1) (fun k hk j=>(hTags k hk j).2.2.2.1)
      (fun k hk j=>(hTags k hk j).2.2.2.2.1) hμT
      (Z p) hZ hCarrier hCenters hRadius hVariance (Scales.R L n:Plane) (p.val n) 0
      ((p.property n).trans (hBox n).le) hDisk hSupp A U V θ ξ
      (fun s hs=>(hCoords s hs).1) (fun s hs=>(hCoords s hs).2.1)
      (fun s hs=>(hCoords s hs).2.2.1) (fun s hs=>(hCoords s hs).2.2.2.1) hChart
    have hInterior:=HierarchyQuietUnstableFacesC1.unstable_faces hT hT1 hq hL8 hL2
      hδ hδmax (show 0≤2*C by linarith only [hC]) hr (hrmax.trans (by norm_num))
      (Nat.le_of_lt_succ n.isLt) (hMargin n) hFlowT hΩtrT hΩ1 hΩTop (μ p) (μ0 p) htrT
      (Eventually.of_forall fun x=>congrFun hInit x)
      (fun k hk j=>(hTags k hk j).1) (fun k hk j=>(hTags k hk j).2.1)
      (fun k hk j=>(hTags k hk j).2.2.1) (fun k hk j=>(hTags k hk j).2.2.2.1)
      (fun k hk j=>(hTags k hk j).2.2.2.2.1) hμT
      (Z p) hZ hCarrier hCenters hRadius hVariance (Scales.R L n:Plane) (p.val n) 0
      ((p.property n).trans (hBox n).le) hDisk hSupp A U V θ ξ
      (fun s hs=>(hCoords s hs).1) (fun s hs=>(hCoords s hs).2.1)
      (fun s hs=>(hCoords s hs).2.2.1) (fun s hs=>(hCoords s hs).2.2.2.1) hChart
    have hEq (t:ℝ)(ht:t∈Icc (0:ℝ) T):U (t/τ)=unstable e p t n:=by
      change ContinuousUnstableObservable.value (axes p n (τ*(t/τ))).1=_
      rw [mul_div_cancel₀ t hτ.ne',hAxEq p n t ⟨ht.1,ht.2.trans hT1⟩]
      rfl
    constructor
    · intro t ht sign hsign hFace
      have hs:t/τ∈Ioo (0:ℝ) S:=⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
      have hFace':U (t/τ)=sign*B*Scales.ReferenceBox.width q L n:=by
        simpa only [mul_assoc] using (hEq t (Ioo_subset_Icc_self ht)).trans hFace
      obtain ⟨hD,hLower,hPos⟩:=hInterior.2 _ hs sign hsign hFace'
      have hG:HasDerivAt (fun x:ℝ=>x/τ) τ⁻¹ t:=by
        simpa only [one_div,id_eq] using! (hasDerivAt_id t).div_const τ
      have hComp:=hD.comp t hG
      have hGerm:(fun s=>unstable e p s n)=ᶠ[𝓝 t](fun s=>U (s/τ)):=by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        exact (hEq s hs).symm
      refine ⟨deriv U (t/τ)/τ,?_,?_⟩
      · simpa only [div_eq_mul_inv] using hComp.congr_of_eventuallyEq hGerm
      · have hp:=div_pos (hPos.trans_le hLower) hτ
        simpa only [mul_div_assoc] using hp
    · intro sign hsign hFace
      have hFace':p.val n=sign*B*Scales.ReferenceBox.width q L n:=by simpa only [mul_assoc] using hFace
      obtain ⟨_,hD,hLower,hPos⟩:=hInitial.2 sign hsign hFace'
      let UD:=derivWithin U (Icc (0:ℝ) S) 0
      have hG:HasDerivWithinAt (fun x:ℝ=>x/τ) τ⁻¹ (Ici 0) 0:=by
        simpa only [one_div,id_eq] using! ((hasDerivAt_id (0:ℝ)).div_const τ).hasDerivWithinAt (s:=Ici 0)
      have hDg:HasDerivWithinAt U UD (Ici 0) ((fun x:ℝ=>x/τ) 0):=by
        simpa only [zero_div] using hD
      have hComp:=hDg.comp 0 hG (fun x hx=>div_nonneg hx hτ.le)
      have hGerm:(fun s=>unstable e p s n)=ᶠ[𝓝[Ici 0] 0](fun s=>U (s/τ)):=by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with s hs hsT
        exact (hEq s ⟨hs,hsT.le⟩).symm
      refine ⟨UD/τ,?_,?_⟩
      · simpa only [div_eq_mul_inv] using hComp.congr_of_eventuallyEq_of_mem hGerm (show (0:ℝ)∈Ici 0 from by simp only [mem_Ici,le_refl])
      · have hp:=div_pos (hPos.trans_le hLower) hτ
        simpa only [UD,mul_div_assoc] using hp
  refine ⟨hNonU,?_,?_⟩
  · intro p t ht hStay n sign hsign hFace
    obtain ⟨T,htT,hT1,hWeak⟩:=hExtend p t ht hStay
    exact (hRun p T (ht.1.trans htT) hT1 hWeak n).1 t ⟨ht.1,htT⟩ sign hsign hFace
  · intro p n sign hsign hFace
    obtain ⟨T,hT,hT1,hWeak⟩:=hInitial p
    exact (hRun p T hT hT1 hWeak n).2 sign hsign hFace


theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,Scales.eta q L n<r/2) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
      ∀{N:ℕ}{hq1:1<q}
      {e:∀p:Parameters q L BRef N,LagrangianEulerEvolution q hq1 (initial q L BRef p)},
      TagData e → QuietHierarchyInitialCarrier.PrefixData e δ →
      (∀p:Parameters q L BRef N,∀H:ℝ,0≤H→H≤1→
      (∀t∈Icc (0:ℝ) H,∀n:Fin (N+1),|unstable e p t n|≤BRef*Scales.ReferenceBox.width q L n)→
      ∀t∈Icc (0:ℝ) H,∀n:Fin (N+1),
        let μ:=QuietHierarchyInitialCarrier.tag e p n
        let μ0:=QuietHierarchyInitialCarrier.initialTag q L BRef p n
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e p).vorticity s))
        let Z:=TransportedCanonicalReference.reference 1 (e p).vorticity
        let axes:=CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j t)))
        axes∈interior SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (centers μ) t<Scales.d q L n*(r/2) ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (fun _ s=>Z s+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2) ∧
      (∀(p:Parameters q L BRef N)(t:ℝ),t∈Ioo (0:ℝ) 1→
        (∀s∈Icc (0:ℝ) t,unstable e p s∈OutwardBoxFirstExit.box
          (fun n:Fin (N+1)=>BRef*Scales.ReferenceBox.width q L n))→
        ∀(n:Fin (N+1))(sign:ℝ),(sign=1∨sign=-1)→
          unstable e p t n=sign*(BRef*Scales.ReferenceBox.width q L n)→
          ∃v:ℝ,HasDerivAt (fun s=>unstable e p s n) v t ∧ 0<sign*v) ∧
      ∀(p:Parameters q L BRef N)(n:Fin (N+1))(sign:ℝ),(sign=1∨sign=-1)→
        p.val n=sign*(BRef*Scales.ReferenceBox.width q L n)→
        ∃v:ℝ,HasDerivWithinAt (fun s=>unstable e p s n) v (Ici 0) 0 ∧ 0<sign*v :=by
  dsimp only
  obtain ⟨η0,hη0,hη01,C,hC,_hTechnical,hAll⟩:=exists_constants_with_allowance_and_gap
    hq hCfr (le_refl _) (by norm_num : (0:ℝ)<1/4) (le_refl (1/4:ℝ))
    ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,_hGeneric,hActual⟩:=hAll L0
  exact ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hActual⟩

end EulerLean.Patch.HierarchyQuietPhysicalFacesC1
