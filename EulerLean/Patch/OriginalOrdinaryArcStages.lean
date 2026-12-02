import EulerLean.Patch.OriginalOrdinaryArcOutgoing
import EulerLean.Patch.OriginalFamilyAdjacentRadius
import EulerLean.Patch.OriginalAbsoluteReceiverShape

/-! Fixed-witness measured arc on an original non-top donor. This consumes
the SAME already chosen501 factory and the genuine inherited packet returned
by the original prefix supplier. Actual original Euler equations supply the
entry error. The full arc is queried only when its endpoint is available. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryArcStages
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open scoped ENNReal Topology

/-- The literal entry margin is paid by one scale preceding every index
and every original physical entry time, including physical zero. -/
theorem eventually_entry_small {q threshold : ℝ} (hq : 3 ≤ q) (hthreshold : 0 < threshold)
    (B C : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      SelectedTriggeredLevelErrorSmallHelper.stateError q L B
        (HierarchySourceActionIntegralC1.actionConstant (2*C))
        (HierarchySourceStableBoundC1.stableConstant (2*C))
        (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ threshold := by
  obtain ⟨L₀,_,hLater⟩ := OriginalAbsoluteReceiverShape.exists_threshold hq hthreshold B C 0 0
  filter_upwards [eventually_ge_atTop L₀] with L hL
  exact fun n t ht=>((hLater L hL).1 n t ht).1.le

/-- Entire original measured-arc conclusion, including original-age data. -/
def FullArcData (q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
    Rpair Cpair Cgrowth target T ta θ : ℝ) (uRef uOut : ℝ → VortexState) (qSection : Circle)
    (N k : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  let n := k+1
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let η := Scales.eta q L n
  let ν := SourceNormalizationExteriorC1.components ta τ d (μ n)
  let Yc := fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
  let ref := SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef
  let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+C)) n
  let Δ := (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)
  let E := max (η^2) (4*(Cstate*Δ))
  HierarchySourceArcConcentrationC1.Concentration η (cstar/16) CArc (ta/τ) Tplus ν
    (velocity ta τ d (fun t=>canonicalVelocity (Ω t))) ∧
  (∀ s ∈ Icc (0:ℝ) Tplus,Metric.infDist (Yc s) (SourceArcSetGeometry.arcSet Tplus
    (fun z=>centralState (uRef z).1 (uRef z).2)) ≤ δarc/2) ∧
  ∃ sout ∈ Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=8*K^2 ∧
    (∃ speed > 0,HasDerivAt (fun s=>SourceSectionRadius.radius (Yc s)) speed sout) ∧
    (∀ s ∈ Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Yc s)=8*K^2 → s=sout) ∧
    |sout-Ta| ≤ Ctime*Δ ∧ ‖Yc sout-ref Ta‖ ≤ Cstate*Δ ∧ E ≤ target ∧
    let te := time ta τ sout
    InheritedData q L n (μ n) te CArc ∧
    ∀ S > 0,te+τ*S ≤ T →
      OutgoingStageData q L T te S rn ap Rpair Cpair Cgrowth K E N n Ω μ uOut
        (Circle.exp (θ-0)*qSection) ∧
      FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ

/-- The true original A/U/V/offset estimate discharges the selected arc's
entry-smallness guard. All501 constants and the physical phase stay literal.
The numerical state-error margin is fixed before the finite cutoff. -/
theorem at_original_entry
    {q L B δ rn ap C ε η T ta Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K hStar
      Rpair Cpair Cgrowth threshold target : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64)
    (hC : 1 ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1) (hta : 0 < ta) (hTplus : 0 ≤ Tplus)
    (hFull : ta+Scales.tau q L (k+1)*Tplus ≤ T) (hk : k+1 < N)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (uRef uOut : ℝ → VortexState) (qSection : Circle)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
      (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ))
    (hQuiet : QuietData q L B δ rn C N eQ p)
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT)
    (hLower : LowerMatchingData q L B N p uOut eQ eT) (ψ : ℝ)
    (Φ : ℝ → ℝ)
    (hSmall : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
      SelectedTriggeredLevelErrorSmallHelper.stateError q L B
        (HierarchySourceActionIntegralC1.actionConstant (2*C))
        (HierarchySourceStableBoundC1.stableConstant (2*C))
        (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ threshold) :
    let n := k+1
    let d := Scales.d q L n
    let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K hStar δ
      rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (eT ψ).vorticity (μ 1) →
    InheritedData q L n (μ 1 n) ta C →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,core n t ≤ d*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) ta,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ k,axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ k,core j t ≤ Scales.d q L j*rn) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,k<j → ∀ i l : Fin 4,l≠i →
      (ap/2)*Scales.d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,k<j → core j t ≤ Scales.d q L j*(ap/64)) →
    (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
        (Φ t,offset q L n (μ 1) t))) →
    unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar →
    FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rpair Cpair Cgrowth target T ta (Φ ta) uRef uOut qSection N k (eT ψ).vorticity (μ 1) := by
  dsimp only
  intro hStages hInherited hMacro hPreBox hPreCore hPreVar hLowBox hLowCore hHighGap hHighCore hΦ hCross
  let n : Fin (N+1) := ⟨k+1,Nat.lt_succ_of_lt hk⟩
  let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  let d := Scales.d q L n
  have hn : (n:ℕ) < N := hk
  have hnN : (n:ℕ) ≤ N := hn.le
  have htaT : ta ≤ T := (le_add_of_nonneg_right
    (mul_nonneg (Scales.tau_pos q L n).le hTplus)).trans hFull
  have hta₁ : ta ≤ 1 := htaT.trans hT₁
  have hrn₁ : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  have hRows := OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrn₁ hC hta hta₁
    degrees hNumeric hQuiet hTag hLower ψ n hn
    (fun t ht=>hMacro t ⟨ht.1,ht.2.trans htaT⟩) hPreBox hPreCore hPreVar
  have hError := (hRows.2.2 ta ⟨hta.le,le_rfl⟩ hStar hCross).trans (hSmall n ta ⟨hta.le,hta₁⟩)
  have hCoordinate := SourceQuietChartPaths.coordinates (hPreBox ta ⟨hta.le,le_rfl⟩)
  have hBox : (action q L n (μ 1) ta,unstable q L n (μ 1) ta,stable q L n (μ 1) ta) ∈ smallSaddleBox := by
    have hA : |action q L n (μ 1) ta-1| ≤ 1/16 := hCoordinate.2.2.1
    have hU : |unstable q L n (μ 1) ta| ≤ 1/16 := hCoordinate.2.2.2.1
    have hV : |stable q L n (μ 1) ta| ≤ 1/16 := hCoordinate.2.2.2.2.1
    refine ⟨?_,?_,?_⟩
    · constructor <;> linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2]
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hU
    · simpa only [Set.mem_Icc,neg_div] using abs_le.mp hV
  have hConfig : (fun i=>center (density d 1 (μ 1 n i ta))-
      SourceRigidResidual.mean (fun j=>center (density d 1 (μ 1 n j ta))))=
      CenteredGeometry.configuration (action q L n (μ 1) ta) (unstable q L n (μ 1) ta)
        (stable q L n (μ 1) ta) (Φ ta) (offset q L n (μ 1) ta) := by
    funext i
    have hi := congrFun (OffsetErrors.configuration_reconstruction
      (fun j=>center (density d 1 (μ 1 n j ta)))) i
    change _+CenteredGeometry.points (axes q L n (μ 1) ta).2
      (axes q L n (μ 1) ta).1.1 (axes q L n (μ 1) ta).1.2 i=_ at hi
    rw [hΦ ta ⟨hta.le,le_rfl⟩] at hi
    exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm _ _))
  have hPreChart (t : ℝ) (ht : t ∈ Icc (0:ℝ) ta) := hPreBox t ht
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT₁ p (uOut 0) hTag ψ hMacro
  obtain ⟨_,hRadius,hSep,hSupport⟩ := OriginalFamilyAdjacentRadius.on_original_tags hδ.le hT₁
    hrn hrnmax hap hapmax p (uOut 0) hTag ψ hMacro hLowBox hLowCore hHighGap hHighCore
  have hInit (i : Fin 4) :
      variance (μ 1 n i ta)+d^2*deficit (Scales.a q L n) (μ 1 n i ta) ≤ C*(Scales.a q L n)^2 ∧
      (∫ x : Plane,μ 1 n i ta x*‖x-center (μ 1 n i ta)‖^24) ≤
        C*d^24*(Scales.eta q L n*(1+ta/Scales.tau q L n))^8 ∧
      (∀ᵐ x ∂(volume:Measure Plane),x ∉ Metric.closedBall (center (μ 1 n i ta))
        (d*(C*SupportScale.polynomialRadius (Scales.eta q L n) (ta/Scales.tau q L n))) → μ 1 n i ta x=0) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hE,hM,hSupp⟩ := hInherited i
    exact ⟨hE,hM,hSupp⟩
  exact hStages k hnN T ta hT hT₁ hta.le hFull hCar (fun _=>ap/2)
    (fun j _=>hRadius j) hSep hSupport hPreChart
    (fun i=>(hInit i).1) (fun i=>(hInit i).2.1) (fun i=>(hInit i).2.2)
    (action q L n (μ 1) ta) (unstable q L n (μ 1) ta) (stable q L n (μ 1) ta) (Φ ta)
    (offset q L n (μ 1) ta) hBox hCoordinate.2.2.2.2.2.1
    (by simpa only [SourceNormalizationExteriorC1.components,time,mul_zero,add_zero,
      TransportMoment.centroid,CorrectedEnergyStatic.center] using hConfig) hError

end EulerLean.Patch.OriginalOrdinaryArcStages
