import EulerLean.Patch.OriginalOrdinaryArcStages
import EulerLean.Patch.OriginalOrdinaryArcPrefixes
import EulerLean.Patch.PresectionDonorCoverage

/-! Genuine compact history up to the SAME measured ordinary section,
followed by its actual outgoing/full-age packet on the original physical
axis. This does not produce a later available interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryArcPastCoverage
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 PresectionReceiverTail PresectionDonorCoverage
open QuietHierarchyEulerParameterFamily (Parameters)
open MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open scoped ENNReal Topology

/-- A compactness bound for the literal reference arc, chosen before
any scale, cutoff, phase or actual history. No new reference is selected. -/
theorem exists_diameter_bound {Tplus εref hStar δarc : ℝ}
    (hTplus : 0 ≤ Tplus) (hεref : 0 < εref)
    (uRef : ℝ → VortexState)
    (hRef : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar εref uRef) :
    ∃ C ≥ (2:ℝ),∀ y : Configuration,
      Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun t=>centralState (uRef t).1 (uRef t).2)) ≤ 2*δarc →
      ∀ i l : Fin 4,‖y i-y l‖ ≤ 2*C := by
  let Y := fun t=>centralState (uRef t).1 (uRef t).2
  have hY : ContinuousOn Y (Icc (0:ℝ) Tplus) := by
    intro t ht
    have hh := hRef.2.1 t ((neg_neg_of_pos hεref).trans_le ht.1)
    exact (proposition22_central_pairs hh.2.1 hh.1).2.1.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  refine ⟨max 2 (M+2*δarc+1),le_max_left _ _,?_⟩
  intro y hy i l
  obtain ⟨z,⟨t,ht,θ,_,rfl⟩,hz⟩ := (Metric.infDist_lt_iff
    (SourceArcSetGeometry.arcSet_nonempty hTplus Y)).mp
      (lt_of_le_of_lt hy (by linarith : 2*δarc<2*δarc+1))
  have hi := (norm_le_pi_norm (y-RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t)) i).trans_lt
    (by simpa only [dist_eq_norm] using hz)
  have hl := (norm_le_pi_norm (y-RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t)) l).trans_lt
    (by simpa only [dist_eq_norm] using hz)
  have href : ‖RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) i-
      RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l‖ ≤ 2*M := by
    change ‖rotation (Circle.exp θ) (Y t i)-rotation (Circle.exp θ) (Y t l)‖ ≤ _
    rw [←map_sub,LinearIsometryEquiv.norm_map]
    have hiM := (norm_le_pi_norm (Y t) i).trans (hM t ht)
    have hlM := (norm_le_pi_norm (Y t) l).trans (hM t ht)
    exact (norm_sub_le _ _).trans (by linarith only [hiM,hlM])
  have he : y i-y l=(y i-RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) i)+
      (RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) i-
        RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l)+
      (RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l-y l) := by abel
  have hN := (norm_add_le ((y i-RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) i)+
      (RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) i-
        RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l))
      (RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l-y l)).trans
        (add_le_add (norm_add_le _ _) (le_refl _))
  rw [←he] at hN
  rw [norm_sub_rev (RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l) (y l)] at hN
  change ‖y i-RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) i‖ < _ at hi
  change ‖y l-RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t) l‖ < _ at hl
  linarith only [hN,hi,hl,href,le_max_right (2:ℝ) (M+2*δarc+1)]

/-- Actual arc concentration gives the physical component core before
its small dimensionless radius is enlarged to d. The pre-entry chart
uses its original half-core. Original TagData supply all moments first. -/
theorem compact_from_concentration {q L B δ rn C δarc ta S Sconc Tplus cstar CArc H : ℝ}
    {N j : ℕ} {hq₀ : 1 < q}
    (hδ : 0 ≤ δ) (hH : H ≤ 1) (hta : 0 ≤ ta) (hS : 0 ≤ S) (hST : S ≤ Tplus)
    (hSc : S ≤ Sconc) (hEnd : time ta (Scales.tau q L j) S ≤ H)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1) (hcstar : cstar ≤ 1)
    (hC : 2 ≤ C) (hδarc : 0 ≤ δarc) (hj : j ≤ N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) (uRef : ℝ → VortexState) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let d := Scales.d q L j
    let τ := Scales.tau q L j
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ j)
    let Y := fun s i=>centers ν i s-SourceRigidResidual.mean (fun l=>centers ν l s)
    (∀ y : Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2)) ≤ 2*δarc → ∀ i l,‖y i-y l‖ ≤ 2*C) →
    (∀ t ∈ Icc (0:ℝ) H,∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) →
    (∀ t ∈ Icc (0:ℝ) ta,HierarchySourceCurrentWeightedDefectC1.axes q L j μ t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)) t ≤ d*(rn/2)) →
    HierarchySourceArcConcentrationC1.Concentration (Scales.eta q L j) (cstar/16) CArc (ta/τ) Sconc ν
      (velocity ta τ d (fun t=>canonicalVelocity ((e ψ).vorticity t))) →
    (∀ s ∈ Icc (0:ℝ) S,Metric.infDist (Y s) (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2)) ≤ δarc/2) →
    CompactThrough q L C (time ta τ S) j μ := by
  dsimp only
  intro hGeometry hMacro hBox hCore hConcentration hTube
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let d := Scales.d q L j
  let τ := Scales.tau q L j
  let ν := SourceNormalizationExteriorC1.components ta τ d (μ j)
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
  have hd := Scales.d_pos q L j
  have hτ := Scales.tau_pos q L j
  have hTime {t : ℝ} (ht : t ∈ Icc (0:ℝ) (time ta τ S)) : t ∈ Icc (0:ℝ) H := ⟨ht.1,ht.2.trans hEnd⟩
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop (μ j) (μ₀ j) (hTr j)
    (fun i=>(hProps j hj i).1) (fun i=>(hProps j hj i).2.1) (fun i=>(hProps j hj i).2.2.1)
    (fun i=>(hProps j hj i).2.2.2.1) (fun i=>(hProps j hj i).2.2.2.2.1)
    (fun i=>(hProps j hj i).2.2.2.2.2) (Scales.R L j:Plane)
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ hH p v hTag ψ hMacro
  have hSupport (t : ℝ) (ht : t ∈ Icc (0:ℝ) (time ta τ S)) (i : Fin 4) :
      ∀ᵐ x ∂(volume:Measure Plane),x ∉ Metric.closedBall (center (μ j i t)) d → μ j i t x=0 := by
    have ht₁ : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,(hTime ht).2.trans hH⟩
    by_cases hBefore : t ≤ ta
    · have hPhysical := (((hReg.2.2.2.2.1 t ht₁ (d*(rn/2))
        (mul_nonneg hd.le (half_pos hrn).le)).mp (hCore t ⟨ht.1,hBefore⟩)) i)
      filter_upwards [hPhysical] with x hx hout
      exact hx (fun hin=>hout (Metric.closedBall_subset_closedBall
        (by nlinarith only [hrnmax,hd.le] : d*(rn/2) ≤ d) hin))
    let σ := (t-ta)/τ
    have hσ : σ ∈ Icc (0:ℝ) S := ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge hBefore)) hτ.le,
      (div_le_iff₀ hτ).mpr (by dsimp only [time] at ht;linarith only [ht.2])⟩
    have hAt : time ta τ σ=t := by dsimp only [time,σ];rw [mul_div_cancel₀ _ hτ.ne'];ring
    have hCAt := hConcentration.1 σ ⟨hσ.1,hσ.2.trans hSc⟩ i
    let r := CArc*SupportScale.polynomialRadius (Scales.eta q L j) (ta/τ+σ)
    have hr : r < cstar/16 := hCAt.2.2.2.2.2.2.2.1.trans_lt hCAt.2.2.2.2.2.2.2.2
    have hNormalized : ∀ᵐ y ∂(volume:Measure Plane),y ∉ Metric.closedBall (center (density d 1 (μ j i t))) r →
        density d 1 (μ j i t) y=0 := by
      have hh := hCAt.2.2.2.2.2.2.1
      change ∀ᵐ y ∂(volume:Measure Plane),y ∉ Metric.closedBall
        (center (density d 1 (μ j i (time ta τ σ)))) r → density d 1 (μ j i (time ta τ σ)) y=0 at hh
      simpa only [hAt] using hh
    have hTopNow := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr j i) (hProps j hj i).2.1 t ht₁).1
    have hPhysical := (SourceCenteredCarrierScalingC1.properties (r:=r) hd hTopNow (hCar t (hTime ht) j hj i)).2.2.2.mpr hNormalized
    filter_upwards [hPhysical] with x hx hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_closedBall
      (mul_le_of_le_one_right hd.le (by linarith only [hr,hcstar] : r ≤ 1)) hin))
  exact PresectionDonorCoverage.through_arc hC hδarc hta ⟨hS,hST⟩ hj (hEnd.trans hH) p v hTag ψ uRef
    hGeometry hTube hBox hSupport

/-- The genuinely truncated arc stays compact even when no measured
outgoing endpoint is yet available. Zero-length prefixes are included. -/
theorem compact_from_prefix
    {q L B δ rn C δarc δtarget ta S Tplus cstar Cgeometry CArc Cscalar rTarget H : ℝ}
    {N j : ℕ} {hq₀ : 1 < q}
    (hδ : 0 ≤ δ) (hH : H ≤ 1) (hta : 0 ≤ ta) (hS : 0 ≤ S) (hST : S ≤ Tplus)
    (hEnd : time ta (Scales.tau q L j) S ≤ H)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1) (hcstar : cstar ≤ 1)
    (hC : 2 ≤ C) (hδarc : 0 ≤ δarc) (hTarget : δtarget ≤ δarc) (hj : j ≤ N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ θ : ℝ) (uRef : ℝ → VortexState) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let d := Scales.d q L j
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    (∀ y : Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2)) ≤ 2*δarc → ∀ i l,‖y i-y l‖ ≤ 2*C) →
    (∀ t ∈ Icc (0:ℝ) H,∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) →
    (∀ t ∈ Icc (0:ℝ) ta,HierarchySourceCurrentWeightedDefectC1.axes q L j μ t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)) t ≤ d*(rn/2)) →
    OriginalOrdinaryArcOutgoing.PrefixData q L Tplus ta S δtarget rTarget cstar Cgeometry CArc Cscalar
      j uRef θ (e ψ).vorticity μ →
    CompactThrough q L C (time ta (Scales.tau q L j) S) j μ := by
  dsimp only
  intro hGeometry hMacro hBox hCore hPrefix
  exact compact_from_concentration hδ hH hta hS hST le_rfl hEnd hrn hrnmax hcstar hC hδarc hj
    p v hTag ψ uRef hGeometry hMacro hBox hCore hPrefix.2.2.2.1
    (fun s hs=>((hPrefix.2.2.2.2.1 s hs).2).trans
      (div_le_div_of_nonneg_right hTarget (by norm_num)))

/-- One already measured section supplies every earlier physical horizon.
The genuine compact history is derived from its concentration and tube;
the outgoing packet retains this exact sout, phase, orbit and full age. -/
theorem through_measured_section
    {q L B δ rn Ccover Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K
      ap Rpair Cpair Cgrowth target H ta θ : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    (hδ : 0 ≤ δ) (hH : H ≤ 1) (hta : 0 ≤ ta) (hbTa : b < Ta) (hTaB : Ta+b < Tplus)
    (hFullEnd : ta+Scales.tau q L (k+1)*Tplus ≤ H)
    (hrn : 0 < rn) (hrnmax : rn ≤ 1) (hcstar : cstar ≤ 1)
    (hC : 2 ≤ Ccover) (hδarc : 0 ≤ δarc) (hRpair : Rpair ≤ 2)
    (hCg : 0 ≤ Cgeometry) (hCgC : Cgeometry ≤ Ccover) (hk : k+1 ≤ N)
    (uRef uOut : ℝ → VortexState) (qSection : Circle)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) e) (ψ : ℝ) :
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ n)
    let Yc := fun s i=>centers ν i s-SourceRigidResidual.mean (fun l=>centers ν l s)
    let ref := SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef
    let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+Cinit)) n
    let Δ := (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp (3/cstar^2*Tplus)
    let E := max ((Scales.eta q L n)^2) (4*(Cstate*Δ))
    (∀ y : Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
      (fun t=>centralState (uRef t).1 (uRef t).2)) ≤ 2*δarc → ∀ i l,‖y i-y l‖ ≤ 2*Ccover) →
    (∀ t ∈ Icc (0:ℝ) H,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) ta,HierarchySourceCurrentWeightedDefectC1.axes q L n μ t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) ta,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n)) t ≤ d*(rn/2)) →
    OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K δ rn ap
      Rpair Cpair Cgrowth target H ta θ uRef uOut qSection N k (e ψ).vorticity μ →
    OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K δ rn ap
      Rpair Cpair Cgrowth target H ta θ uRef uOut qSection N k (e ψ).vorticity μ ∧
    ∃ sout ∈ Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=8*K^2 ∧
      let te := time ta τ sout
      let S := (H-te)/τ
      0 < S ∧ CompactThrough q L Ccover te n μ ∧
      OutgoingStageData q L H te S rn ap Rpair Cpair Cgrowth K E N n (e ψ).vorticity μ uOut
        (Circle.exp (θ-0)*qSection) ∧
      FullAgeImpulseData H q L δ Tplus Cgeometry K ta sout S N k (e ψ).vorticity μ ∧
      ∀ T ≤ H,ThroughHorizon q L δ Ccover K T N k (e ψ).vorticity μ := by
  dsimp only
  intro hGeometry hMacro hBox hCore hFull
  refine ⟨hFull,?_⟩
  obtain ⟨hConc,hTube,sout,hSo,hRadius,_,_,_,_,_,_,hStage⟩ := hFull
  let τ := Scales.tau q L (k+1)
  let te := time ta τ sout
  let S := (H-te)/τ
  have hτ : 0 < τ := Scales.tau_pos q L (k+1)
  have hsout : 0 < sout := (sub_pos.mpr hbTa).trans hSo.1
  have hsT : sout < Tplus := hSo.2.trans hTaB
  have hteH : te < H := by
    change ta+τ*Tplus ≤ H at hFullEnd
    dsimp only [te,time]
    linarith only [hFullEnd,mul_lt_mul_of_pos_left hsT hτ]
  have hS : 0 < S := div_pos (sub_pos.mpr hteH) hτ
  have hEnd : te+τ*S=H := by dsimp only [S];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hCompact := compact_from_concentration hδ hH hta hsout.le hsT.le hsT.le hteH.le hrn hrnmax hcstar
    hC hδarc hk p (uOut 0) hTag ψ uRef hGeometry hMacro hBox hCore hConc
    (fun s hs=>hTube s ⟨hs.1,hs.2.trans hsT.le⟩)
  have hOutgoing := hStage S hS hEnd.le
  refine ⟨sout,hSo,hRadius,hS,hCompact,hOutgoing.1,hOutgoing.2,?_⟩
  intro T hTH
  exact Or.inr ⟨H,ta,sout,S,_,rn,ap,Rpair,Cpair,Cgrowth,Tplus,Cgeometry,uOut,
    Circle.exp (θ-0)*qSection,hH,hta,hsout.le,hRpair,hCg,hCgC,hEnd.le,
    hTH.trans_eq hEnd.symm,(fun _=>hCompact),hOutgoing.1,hOutgoing.2⟩

end EulerLean.Patch.OriginalOrdinaryArcPastCoverage
