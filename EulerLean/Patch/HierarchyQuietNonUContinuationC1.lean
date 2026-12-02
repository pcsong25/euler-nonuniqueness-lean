import EulerLean.Patch.HierarchyAllQuietPrefixOtherStopsC1
import EulerLean.Patch.QuietHierarchyInitialNonUPrefixC1
import EulerLean.Patch.QuietHierarchyFiniteTagDataC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.SourceQuietChartPaths
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual continuation of every non-U quiet guard on a U-box-safe prefix

Source pp.33--35,68--69. Numeric Ccap and c retain the SAME entire technical
concentration witness before Cvar=2*C/BRef and the selected-L generic
quiet capability before the actual non-U output. ONE late L precedes every finite
cutoff and history. A late ALL-index eta<r/2 margin is merged into the
existing lower L; every inherited source/scale/macro margin is retained.

The SAME actual canonical Euler family supplies all original tag inputs,
continuous core/macro radii, variance and normalized axes internally.
The ONLY stopped condition supplied is the actual global auxiliary-U
shooting-box bound. A finite closed product guard retains the genuine
rotation-saturated source box, core<=d*r/2, macro<=delta*R and variance
<=8*C*a^2. Existing actual all-quiet prefix improvements give strict
interior room on every positive safe prefix. Primary closed-set continuous
induction removes all these non-U guards simultaneously. BOTH first
moments and actual centroid scaling precede the centered-carrier bridge;
weak physical closed d*r/2 pulls into normalized OPEN r, while the actual
polynomial carrier gives strict improvement back into physical d*r/2.

The whole unit-time flow/reference, unsigned tags and original disk age
are unchanged; only the query prefix is shortened. H=0 uses actual initial
data. No supplied monitor, non-U safe-prefix callback, future geometry,
continuous phase, narrower-U nonexit or quiet selection is assumed or
concluded. The intentional U-face exits remain the later shooting problem.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietNonUContinuationC1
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
      ∀p:Parameters q L BRef N,∀H:ℝ,0≤H→H≤1→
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
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2 :=by
  dsimp only
  classical
  obtain ⟨η0,hη0,hη01,C,hC,hTechnical,hAll⟩:=
    HierarchyAllQuietPrefixOtherStopsC1.exists_constants_with_allowance_and_gap
      hq hCfr hCap hc hcmax ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,hTechnical,?_⟩
  intro L0
  obtain ⟨Lη,hLη,_,hEtaHalf⟩:=Scales.SourceEtaSmall.exists_threshold hq (half_pos hr) L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hGeneric,hActual⟩:=hAll Lη
  have hHalf:=fun n=>(hEtaHalf L hLower n).2.1
  refine ⟨L,hLη.trans hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,
    hTimeMargin,hBox,hStatic,hMacroAll,hGeneric,?_⟩
  intro N hq1 e he hPrefix p H hH hH1 hUbox
  let μ:=QuietHierarchyInitialCarrier.tag e p
  let μ0:=QuietHierarchyInitialCarrier.initialTag q L
    (HierarchyQuietUnstableFacesC1.referenceConstant (2*C)) p
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e p).vorticity s))
  let Z:=TransportedCanonicalReference.reference 1 (e p).vorticity
  let core:=fun n:Fin (N+1)=>SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ n))
  let macroRadius:=fun n:Fin (N+1)=>SourceSupportRadiusContinuity.rawRadius (μ0 n) F
    (fun _ s=>Z s+(Scales.R L n:Plane))
  let axes:=fun (n:Fin (N+1)) t=>CenteredChart.axesCLM
    (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t)))
  let vs:=fun (n:Fin (N+1)) t=>∑j:Fin 4,variance (μ n j t)
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hInit,htr,hTags,_⟩:=QuietHierarchyFiniteTagDataC1.properties he hPrefix p
  have hTagEq (n:Fin (N+1)):μ n=(fun j=>FiniteDiskEulerContinuity.tag (e p)
      (Scales.a q L n) (QuietHierarchyEulerParameterFamily.centers q L
        (HierarchyQuietUnstableFacesC1.referenceConstant (2*C)) p (n,j))):=by
    funext j
    simp only [μ,QuietHierarchyInitialCarrier.tag,dif_pos (Nat.le_of_lt_succ n.isLt),Fin.eta]
  have hInitEq (n:Fin (N+1)):μ0 n=(fun j=>TranslatedDiskLp.density (Scales.a q L n)
      (QuietHierarchyEulerParameterFamily.centers q L
        (HierarchyQuietUnstableFacesC1.referenceConstant (2*C)) p (n,j))):=by
    funext j
    simp only [μ0,QuietHierarchyInitialCarrier.initialTag,dif_pos (Nat.le_of_lt_succ n.isLt),Fin.eta]
  have hRegular (n:Fin (N+1)):
      ContinuousOn (core n) (Icc (0:ℝ) 1) ∧ ContinuousOn (macroRadius n) (Icc (0:ℝ) 1) ∧
      ContinuousOn (vs n) (Icc (0:ℝ) 1) ∧ ContinuousOn (axes n) (Icc (0:ℝ) 1) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,core n t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ n j t)) R→μ n j t x=0) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,macroRadius n t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane)) R→μ n j t x=0) ∧
      ∀t∈Icc (0:ℝ) 1,∀j,center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j t))=
        (Scales.d q L n)⁻¹ • center (μ n j t):=by
    have hn:((n:ℕ)≤N):=Nat.le_of_lt_succ n.isLt
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L n)
      hflow hΩtr hΩ1 hΩTop (μ n) (μ0 n) (htr n)
      (fun j=>(hTags n hn j).1) (fun j=>(hTags n hn j).2.1)
      (fun j=>(hTags n hn j).2.2.1) (fun j=>(hTags n hn j).2.2.2.1)
      (fun j=>(hTags n hn j).2.2.2.2.1) (fun j=>(hTags n hn j).2.2.2.2.2) (Scales.R L n:Plane)
    dsimp only at hh
    obtain ⟨_,_,hCore,hMacro,hCI,hMI,_,hVar,hMom,hY,_,_,_,_⟩:=hh
    exact ⟨hCore,hMacro,hVar,CenteredChart.axesCLM.continuous.comp_continuousOn hY,hCI,hMI,
      fun t ht j=>(hMom t ht j).2.2⟩
  have hAxEq (n:Fin (N+1)) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      axes n t=CenteredChart.axesCLM (normalizedCenters e p t n):=by
    apply congrArg CenteredChart.axesCLM
    funext j
    have hh:=(hRegular n).2.2.2.2.2.2 t ht j
    simpa only [μ,QuietHierarchyInitialCarrier.tag,dif_pos (Nat.le_of_lt_succ n.isLt),radii,
      normalizedCenters,CorrectedEnergyStatic.center,Fin.eta] using hh
  let Good:Set ℝ:={t|∀n:Fin (N+1),axes n t∈SourceQuietChartClosure.sourceBox ∧
    core n t≤Scales.d q L n*(r/2) ∧ macroRadius n t≤δ*Scales.R L n ∧ vs n t≤8*C*(Scales.a q L n)^2}
  let Strict:=fun t=>∀n:Fin (N+1),axes n t∈interior SourceQuietChartClosure.sourceBox ∧
    core n t<Scales.d q L n*(r/2) ∧ macroRadius n t<δ*Scales.R L n ∧ vs n t<8*C*(Scales.a q L n)^2
  have hStart:Strict 0:=by
    obtain ⟨_,_,_,_,_,hP⟩:=QuietHierarchyInitialNonUPrefixC1.exists_prefix
      (half_pos hr) hC hBox hHalf he hPrefix
    obtain ⟨tp,htp,_,hAt⟩:=hP p
    intro n
    have h0:=hAt 0 ⟨le_rfl,htp.le⟩ n
    have h0':core n 0<(r/2)*Scales.d q L n ∧ vs n 0<8*C*(Scales.a q L n)^2 ∧
        axes n 0∈interior SourceQuietChartClosure.sourceBox ∧
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
          (Z 0+(Scales.R L n:Plane)) (3*δ*Scales.R L n/4)→μ n j 0 x=0:=by
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [core,hTagEq n,hInitEq n,radii] using h0.1
      · simpa only [vs,hTagEq n,radii] using h0.2.1
      · simpa only [axes,hTagEq n,radii] using h0.2.2.1
      · intro j
        simpa only [Z,hTagEq n,radii] using (h0.2.2.2.2 j).2
    have hMacro0:macroRadius n 0≤3*δ*Scales.R L n/4:=((hRegular n).2.2.2.2.2.1
      0 ⟨le_rfl,zero_le_one⟩ _ (by have hRpos:=Scales.R_pos L n;positivity)).mpr h0'.2.2.2
    exact ⟨h0'.2.2.1,by simpa only [mul_comm] using h0'.1,
      hMacro0.trans_lt (by have hR:=Scales.R_pos L n; nlinarith only [hδ,hR]),h0'.2.1⟩
  have hImprove (T:ℝ) (hT:0<T) (hTH:T≤H) (hSafe:Icc (0:ℝ) T⊆Good):Strict T:=by
    have hT1:T≤1:=hTH.trans hH1
    have hTime (k:ℕ) (s:ℝ) (hs:s∈Icc (0:ℝ) (T/Scales.tau q L k)):
        Scales.tau q L k*s∈Icc (0:ℝ) T:=by
      exact ⟨mul_nonneg (Scales.tau_pos q L k).le hs.1,
        (mul_comm _ _).le.trans ((le_div_iff₀ (Scales.tau_pos q L k)).mp hs.2)⟩
    have hCarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t x=0:=by
      intro t ht k hk
      exact ((hRegular ⟨k,Nat.lt_succ_of_le hk⟩).2.2.2.2.2.1
        t ⟨ht.1,ht.2.trans hT1⟩ _ (by have hRpos:=Scales.R_pos L k;positivity)).mp (hSafe ht ⟨k,Nat.lt_succ_of_le hk⟩).2.2.1
    have hTopNow (k:ℕ) (hk:k≤N) (j:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T):MemLp (μ k j t) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k j) (hTags k hk j).2.1
        t ⟨ht.1,ht.2.trans hT1⟩).1
    have hQuiet:∀k≤N,∀s∈Icc (0:ℝ) (T/Scales.tau q L k),
        let νk:=SourceNormalizationExteriorC1.components 0 (Scales.tau q L k) (Scales.d q L k) (μ k)
        (∃A U V θ:ℝ,∃ξ:Plane,|A-1|≤1/16 ∧ |U|≤1/16 ∧ |V|≤1/16 ∧ ‖ξ‖≤1/16 ∧
          CenteredChart.axesCLM (fun j=>centers νk j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) ∧
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers νk j s) r→νk j s x=0:=by
      intro k hk s hs
      let n:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
      have ht:=hTime k s hs
      have hx:axes n (Scales.tau q L k*s)∈SourceQuietChartClosure.sourceBox:=(hSafe ht n).1
      obtain ⟨_,_,hA,hU,hV,hξ,θ,hEq⟩:=SourceQuietChartPaths.coordinates hx
      refine ⟨⟨_,_,_,θ,_,hA,hU,hV,hξ,?_⟩,?_⟩
      · simpa only [axes,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,SourceNormalizationJetsC1.time,zero_add] using hEq
      · intro j
        have hp:=((hRegular n).2.2.2.2.1 _ ⟨ht.1,ht.2.trans hT1⟩ _
          (mul_nonneg (Scales.d_pos q L k).le (half_pos hr).le)).mp (hSafe ht n).2.1 j
        have hb:=SourceCenteredCarrierScalingC1.properties (r:=r/2) (Scales.d_pos q L k)
          (hTopNow k hk j _ ht) (hCarrier _ ht k hk j)
        have hn:=hb.2.2.2.mp hp
        simp only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,
          SourceNormalizationJetsC1.time,zero_add]
        filter_upwards [hn] with x hx hout
        exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hr) hin))
    intro n
    let τ:=Scales.tau q L n
    let ζ:=fun s=>axes n (τ*s)
    let S:=Icc (0:ℝ) (T/τ)
    have hζ:∀s∈S,ζ s∈SourceQuietChartClosure.sourceBox:=fun s hs=>(hSafe (hTime n s hs) n).1
    obtain ⟨θ,hCoords⟩:=SourceQuietChartPaths.exists_phase ζ S hζ
    let A:=fun s=>Intrinsic.A (ζ s).1.1 (ζ s).1.2
    let U:=fun s=>ContinuousUnstableObservable.value (ζ s).1
    let V:=fun s=>CanonicalQuietStopMonitorsC1.stableValue (ζ s).1
    let ξ:=fun s=>(ζ s).2
    have hUb (s:ℝ) (hs:s∈S):|U s|≤HierarchyQuietUnstableFacesC1.referenceConstant (2*C)*Scales.ReferenceBox.width q L n:=by
      change |ContinuousUnstableObservable.value (axes n (τ*s)).1|≤_
      rw [hAxEq n _ ⟨(hTime n s hs).1,(hTime n s hs).2.trans hT1⟩]
      exact hUbox _ ⟨(hTime n s hs).1,(hTime n s hs).2.trans hTH⟩ n
    have hDisk (j:Fin 4):μ0 n j=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
        ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration 1 (p.val n) 0 0 0 j):=by
      exact Eventually.of_forall fun x=>by
        simp only [μ0,QuietHierarchyInitialCarrier.initialTag,dif_pos (Nat.le_of_lt_succ n.isLt),
          QuietHierarchyEulerParameterFamily.centers,TranslatedDiskLp.density,
          InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    have hh:=hActual zero_lt_one le_rfl (Nat.le_of_lt_succ n.isLt)
      hflow hΩtr hΩ1 hΩTop μ μ0 (fun k _ j=>htr k j) (Eventually.of_forall fun x=>congrFun hInit x)
      (fun k hk j=>(hTags k hk j).1) (fun k hk j=>(hTags k hk j).2.1)
      (fun k hk j=>(hTags k hk j).2.2.1) (fun k hk j=>(hTags k hk j).2.2.2.1)
      (fun k hk j=>(hTags k hk j).2.2.2.2.1) (fun k hk j=>(hTags k hk j).2.2.2.2.2)
      hT hT1 hCarrier hQuiet (fun t ht=>(hSafe ht n).2.2.2)
      (p.val n) 0 ((p.property n).trans (hBox n).le) hDisk A U V θ ξ
      (fun s hs=>(hCoords s hs).1) hUb (fun s hs=>(hCoords s hs).2.2.1)
      (fun s hs=>(hCoords s hs).2.2.2.1) (fun s hs=>by
        simpa only [ζ,axes,τ,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,SourceNormalizationJetsC1.time,zero_add]
          using (hCoords s hs).2.2.2.2)
    obtain ⟨_,_,_,hCon,_,_,_,hShape,hPhysical⟩:=hh
    let s:=T/τ
    have hs:s∈S:=⟨div_nonneg hT.le (Scales.tau_pos q L n).le,le_rfl⟩
    have hClock:τ*s=T:=mul_div_cancel₀ T (Scales.tau_pos q L n).ne'
    have hClockPhysical:Scales.tau q L n*s=T:=hClock
    have hShapeT:=hShape s hs
    have hMem:axes n T∈SourceQuietChartClosure.sourceBox:=(hSafe ⟨hT.le,le_rfl⟩ n).1
    have hTrace:=SourceQuietChartPaths.coordinates hMem
    have hInt:axes n T∈interior SourceQuietChartClosure.sourceBox:=by
      apply SourceQuietChartInterior.mem_interior hMem
      · exact (show |Intrinsic.A (axes n T).1.1 (axes n T).1.2-1|<1/32 by simpa only [A,ζ,hClock] using hShapeT.1).trans (by norm_num : (1/32:ℝ)<1/16)
      · rw [←hTrace.1]
        simpa only [U,ζ,hClock] using (hUb s hs).trans_lt (hBox n)
      · rw [←hTrace.2.1]
        exact (show |CanonicalQuietStopMonitorsC1.stableValue (axes n T).1|<1/32 by simpa only [V,ζ,hClock] using hShapeT.2.1).trans (by norm_num : (1/32:ℝ)<1/16)
      · exact (show ‖(axes n T).2‖<1/32 by simpa only [ξ,ζ,hClock] using hShapeT.2.2.1).trans (by norm_num : (1/32:ℝ)<1/16)
    let R:=C*SupportScale.polynomialRadius (Scales.eta q L n) s
    have hR:0≤R:=by
      dsimp only [R,SupportScale.polynomialRadius]
      have hC0:0≤C:=by linarith only [hC]
      have hηpos:=Scales.eta_pos q L n
      have hspos:0<1+s:=by linarith only [hs.1]
      positivity
    have hNorm (j:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j T))) R→
        CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n j T) x=0:=by
      simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,SourceNormalizationJetsC1.time,zero_add,hClockPhysical,R]
        using (hCon.1 s hs j).2.2.2.2.2.2.1
    have hCore:core n T≤Scales.d q L n*R:=((hRegular n).2.2.2.2.1 T ⟨hT.le,hT1⟩ _
      (mul_nonneg (Scales.d_pos q L n).le hR)).mpr (fun j=>
        (SourceCenteredCarrierScalingC1.properties (r:=R) (Scales.d_pos q L n)
          (hTopNow n (Nat.le_of_lt_succ n.isLt) j T ⟨hT.le,le_rfl⟩)
          (hCarrier T ⟨hT.le,le_rfl⟩ n (Nat.le_of_lt_succ n.isLt) j)).2.2.2.mpr (hNorm j))
    have hMacro:macroRadius n T≤3*δ*Scales.R L n/4:=((hRegular n).2.2.2.2.2.1 T ⟨hT.le,hT1⟩ _
      (by have hRpos:=Scales.R_pos L n;positivity)).mpr (fun j=>(hPhysical T ⟨hT.le,le_rfl⟩).2.2 j |>.2.2.1)
    refine ⟨hInt,hCore.trans_lt (mul_lt_mul_of_pos_left hShapeT.2.2.2.1 (Scales.d_pos q L n)),
      hMacro.trans_lt (by have hR0:=Scales.R_pos L n;nlinarith only [hδ,hR0]),?_⟩
    have hVar:vs n T≤4*C*(Scales.a q L n)^2:=(hPhysical T ⟨hT.le,le_rfl⟩).2.1
    have ha:0<(Scales.a q L n)^2:=sq_pos_of_pos (Scales.a_pos q L n)
    have hCa:=mul_pos (lt_of_lt_of_le zero_lt_one hC) ha
    nlinarith only [hVar,hCa]
  let K:Set (Fin (N+1)→FullChartSmooth.AxesOffset×ℝ×ℝ×ℝ):=
    Set.pi univ (fun n=>SourceQuietChartClosure.sourceBox ×ˢ
      (Iic (Scales.d q L n*(r/2)) ×ˢ (Iic (δ*Scales.R L n) ×ˢ Iic (8*C*(Scales.a q L n)^2))))
  let Γ:=fun t n=>(axes n t,core n t,macroRadius n t,vs n t)
  have hΓ:ContinuousOn Γ (Icc (0:ℝ) H):=continuousOn_pi.mpr fun n=>
    ((hRegular n).2.2.2.1.prodMk ((hRegular n).1.prodMk
      ((hRegular n).2.1.prodMk (hRegular n).2.2.1))).mono (Icc_subset_Icc_right hH1)
  have hK:IsClosed K:=isClosed_set_pi fun n _=>SourceQuietChartClosure.isCompact_sourceBox.isClosed.prod
    (isClosed_Iic.prod (isClosed_Iic.prod isClosed_Iic))
  have hClosed:IsClosed (Good∩Icc (0:ℝ) H):=by
    convert (hΓ.preimage_isClosed_of_isClosed isClosed_Icc hK) using 1
    ext t
    simp only [Good,Γ,K,mem_inter_iff,mem_ofPred_eq,mem_preimage,Set.mem_pi,mem_univ,true_implies,
      mem_prod,mem_Iic]
    exact and_comm
  have hNear (t:ℝ) (ht:t∈Icc (0:ℝ) H) (hStrict:Strict t):Good∈𝓝[Icc (0:ℝ) H] t:=by
    have hN (n:Fin (N+1)):∀ᶠs in 𝓝[Icc (0:ℝ) H] t,
        axes n s∈SourceQuietChartClosure.sourceBox ∧ core n s≤Scales.d q L n*(r/2) ∧
        macroRadius n s≤δ*Scales.R L n ∧ vs n s≤8*C*(Scales.a q L n)^2:=by
      have hSub:Icc (0:ℝ) H⊆Icc (0:ℝ) 1:=Icc_subset_Icc_right hH1
      have ha:=((hRegular n).2.2.2.1.mono hSub t ht).eventually
        (mem_interior_iff_mem_nhds.mp (hStrict n).1)
      have hc:=((hRegular n).1.mono hSub t ht).eventually (gt_mem_nhds (hStrict n).2.1)
      have hm:=((hRegular n).2.1.mono hSub t ht).eventually (gt_mem_nhds (hStrict n).2.2.1)
      have hv:=((hRegular n).2.2.1.mono hSub t ht).eventually (gt_mem_nhds (hStrict n).2.2.2)
      filter_upwards [ha,hc,hm,hv] with s ha hc hm hv
      exact ⟨ha,hc.le,hm.le,hv.le⟩
    exact Filter.eventually_all.mpr hN
  have hAllGood:Icc (0:ℝ) H⊆Good:=hClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (fun n=>⟨interior_subset (hStart n).1,(hStart n).2.1.le,(hStart n).2.2.1.le,(hStart n).2.2.2.le⟩)
    (fun t ht hPast=>by
      have hStrict:Strict t:=by
        by_cases ht0:t=0
        · simpa only [ht0] using hStart
        · exact hImprove t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2.le hPast
      have hh:=hNear t (Ico_subset_Icc_self ht) hStrict
      have hsub:Ioc t H⊆Icc (0:ℝ) H:=fun s hs=>⟨ht.1.trans hs.1.le,hs.2⟩
      rw [←nhdsWithin_Ioc_eq_nhdsGT ht.2]
      exact (nhdsWithin_mono t hsub) hh)
  intro t ht
  have hStrict:Strict t:=by
    by_cases ht0:t=0
    · simpa only [ht0] using hStart
    · exact hImprove t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2 (fun s hs=>hAllGood ⟨hs.1,hs.2.trans ht.2⟩)
  exact hStrict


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
      ∀p:Parameters q L BRef N,∀H:ℝ,0≤H→H≤1→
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
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2 :=by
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

end EulerLean.Patch.HierarchyQuietNonUContinuationC1
