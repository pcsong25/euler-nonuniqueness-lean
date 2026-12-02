import EulerLean.Patch.SelectedTriggeredLevelErrorC1
import EulerLean.Patch.SelectedTriggeredLevelErrorSmallC1
import EulerLean.Patch.SelectedCurrentInheritedEntryC1

/-! Small actual attained-level entry.
Printed23,(3.11);35--36;59--60: retain the original stopped-prefix
and given-pair outputs, and pay the literal entry MAX at one all-later
scale chosen before every cutoff/family. Genuine original tag transport
supplies physical inherited concentration with SAME C and full t/tau.
No existence of a crossing, arc containment, deadline or stage is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedAttainedEntrySmallHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic TransportMoment
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedCurrentConcentrationC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open HierarchySourceCurrentWeightedDefectC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology

theorem exists_small_attained_entry : ∃ Cmatch:ℝ,0<Cmatch ∧
    ∀hStar:ℝ,|hStar|≤1/16 →
    ∀{q:ℝ},3≤q→∀B C:ℝ,∀{entryTol:ℝ},0<entryTol→
    ∃Lentry:ℝ,0≤Lentry ∧ ∀L:ℝ,Lentry≤L→
    ∀ {δ rn ap Cfr sEnt c ε η Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ tin S:ℝ},
    0<δ → δ≤1/64 → 0<rn → rn≤1/16 → 1≤C →
    ∀ degrees:Finset ℕ,QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ {N:ℕ} {hq0:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N}
    {u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)},
    QuietData q L B δ rn C N eQ pquiet →
    TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT →
    LowerMatchingData q L B N pquiet u eQ eT →
    SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N pquiet u eQ eT →
    ∀(ψ:ℝ)(n:Fin (N+1)),(n:ℕ)<N → 0≤tin → 0≤S →
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let T:=tin+τ*S
    0<T → T≤1 → tin/τ≤1 →
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    ∀(_hMacro:∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
        (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)
      (_hBox:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→axes q L k (μ 1) t∈SourceQuietChartClosure.sourceBox)
      (_hCore:∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)
      (_hHighGap:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
        (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)
      (_hHighCore:∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))
      (Φ:Fin 2→ℝ→ℝ)
      (_hGiven:GivenCoefficientPairData q L δ 0 (T/τ) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ)
      (_hHalfCore:∀t∈Icc (0:ℝ) T,core n t≤d*(rn/2))
      (_hVariance:∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(Scales.a q L n)^2)
      (_hGap:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase (n:ℕ),∀i j:Fin 4,j≠i→
        c*Scales.d q L k+2*core k t≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖),
    let A:=fun h s=>action q L n (μ h) (time tin τ s)
    let U:=fun h s=>unstable q L n (μ h) (time tin τ s)
    let V:=fun h s=>stable q L n (μ h) (time tin τ s)
    let Δ:=fun s=>U 1 s-U 0 s
    let a:=fun s=>SourceSaddleRateDifference.effectiveRate (A 1 s,U 1 s,V 1 s) (A 0 s,U 0 s,V 0 s)
    ∀(_hEarly:∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)
      (_hLate:∀s∈Icc sEnt S,(cw/2)*Scales.epsilon q L n≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
        CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*Scales.epsilon q L n)
      (_hTerminal:sEnt≤S→Δ S≤hStar),
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ ∧
    GivenCoefficientPairData q L δ 0 (T/τ) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
    ∀ t∈Icc (0:ℝ) T,
      unstable q L n (μ 1) t-unstable q L n (μ 0) t=hStar →
    let p:=actualParameters q L (μ 1) n (Φ 1) t
    let w:=Scales.ReferenceBox.width q L n
    let E:=max (|HierarchySourceActionIntegralC1.actionConstant (2*C)| *
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*t)
      (max (|B| *w) (max (|HierarchySourceStableBoundC1.stableConstant (2*C)| *w)
        (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *
          Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))))
    let y:=fun i=>center (density d 1 (μ 1 n i t))
    let Yc:=fun i=>y i-Vortex.centroid (y 0) (y 1) (y 2) (y 3)
    max (max |p.1.1-1| (max |p.1.2.1-hStar| |p.1.2.2|)) ‖p.2.2‖≤E ∧
      ‖Yc-CenteredGeometry.configuration 1 hStar 0 (Φ 1 t) 0‖≤Cmatch*E ∧
      HierarchySourceArcOutgoingInheritedDataUniformC1.InheritedData q L n (μ 1 n) t C ∧
      E<entryTol ∧ Cmatch*E<entryTol ∧
      max (max |p.1.1-1| (max |p.1.2.1-hStar| |p.1.2.2|)) ‖p.2.2‖<entryTol ∧
      ‖Yc-CenteredGeometry.configuration 1 hStar 0 (Φ 1 t) 0‖<entryTol :=by
  obtain ⟨Cmatch,hCm,hAll⟩:=SelectedTriggeredLevelErrorHelper.triggered_level_error_at
  refine ⟨Cmatch,hCm,?_⟩
  intro hStar hStarBound q hq B C entryTol hTol
  obtain ⟨Lentry,hLentry,hUniform⟩:=SelectedTriggeredLevelErrorSmallHelper.exists_threshold hq
    B (HierarchySourceActionIntegralC1.actionConstant (2*C))
    (HierarchySourceStableBoundC1.stableConstant (2*C))
    (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) Cmatch hTol
  refine ⟨Lentry,hLentry,?_⟩
  intro L hL δ rn ap Cfr sEnt c ε η Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ tin S
    hδ hδmax hrn hrnmax hC degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower hCurCap
    ψ n hn htin hS
  dsimp only
  intro hT hEnd hPre
  let τ:=Scales.tau q L n
  let T:=tin+τ*S
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  intro hMacro hBox hCore hHighGap hHighCore Φ hGiven hHalfCore hVariance hGap hEarly hLate hTerminal
  have hOld:=hAll hStar hStarBound hq hδ hδmax hrn hrnmax hC degrees hNumeric
    hQuiet hTagT hLower hCurCap ψ n hn htin hS hT hEnd hPre
    hMacro hBox hCore hHighGap hHighCore Φ hGiven hHalfCore hVariance hGap hEarly hLate hTerminal
  refine ⟨hOld.1,hOld.2.1,?_⟩
  intro t ht hLevel
  have hPoint:=hOld.2.2 t ht hLevel
  have hSmall:=hUniform L hL (n:ℕ) t ⟨ht.1,ht.2.trans hEnd⟩
  have hCError:Cmatch*SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C))
      (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t<entryTol:=by
    simpa only [abs_of_pos hCm] using hSmall.2.2
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties pquiet (u 0) hTagT ψ
  have hInherited:=SelectedCurrentInheritedEntryHelper.selected_current_inherited_at
    hTP.1 (fun i=>hTP.2.2.2.2.2.1 n i)
    (fun i=>(hTP.2.2.2.2.2.2.1 n (Nat.le_of_lt hn) i).1)
    (fun i=>(hTP.2.2.2.2.2.2.1 n (Nat.le_of_lt hn) i).2.1)
    (fun i=>(hTP.2.2.2.2.2.2.1 n (Nat.le_of_lt hn) i).2.2.1)
    (fun i=>(hTP.2.2.2.2.2.2.1 n (Nat.le_of_lt hn) i).2.2.2.1)
    hOld.1 hT hEnd t ht
  exact ⟨hPoint.1,hPoint.2,hInherited.2,hSmall.2.1,hCError,
    hPoint.1.trans_lt hSmall.2.1,hPoint.2.trans_lt hCError⟩

end EulerLean.Patch.SelectedAttainedEntrySmallHelper
