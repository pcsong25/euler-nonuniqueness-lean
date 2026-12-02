import EulerLean.Patch.OriginalOrdinaryArcOutgoing
import EulerLean.Patch.OriginalFamilyAdjacentRadius
import EulerLean.Patch.OriginalAbsoluteReceiverIncomingMatch
import EulerLean.Patch.SelectedCurrentInheritedEntryC1

/-! Ordinary non-top arcs on the SAME original finite Euler histories.
Actual current concentration supplies inherited entry moments; the absolute
original chart estimate supplies entry matching. Only each tested prefix is
required to exist. No outgoing crossing or second top datum is constructed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryArcPrefixes
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling CorrectedEnergyStatic ClusterCorrectedTransport
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCurrentConcentrationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- A uniform separation on the ENTIRE true positive isolated branch,
not a compact-arc minimum depending on the future outgoing section. -/
theorem incoming_reference_separation {hStar εref : ℝ} (hεref : 0 < εref)
    {uRef : ℝ → VortexState}
    (hRef : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar εref uRef)
    (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) (i j : Fin 4) (hij : i ≠ j) :
    (1/2:ℝ) ≤ ‖SourceArcCenteredReference.reference (Circle.exp θ) uRef s i-
      SourceArcCenteredReference.reference (Circle.exp θ) uRef s j‖ := by
  have hAt := hRef.2.1 s ((neg_neg_of_pos hεref).trans_le hs)
  have hB := Outgoing.branch_separation hAt.1.1 hAt.1.2.1
    hAt.2.2.1 hAt.2.2.2.1 hAt.2.2.2.2.1
  have hroot : (5/4:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hz : (1/2:ℝ) ≤ 2*‖(uRef s).1‖ := by
    nlinarith only [hB.2.2.2,Real.sqrt_nonneg 2,norm_nonneg (uRef s).1]
  have hw : (1/2:ℝ) ≤ 2*‖(uRef s).2‖ := by
    nlinarith only [hB.2.2.1,hroot,norm_nonneg (uRef s).2]
  have hz' : (1/2:ℝ) ≤ ‖(2:Plane)*(uRef s).1‖ := by simpa using hz
  have hw' : (1/2:ℝ) ≤ ‖(2:Plane)*(uRef s).2‖ := by simpa using hw
  have hm : (3/4:ℝ) ≤ ‖(uRef s).1-(uRef s).2‖ := by
    nlinarith only [hB.1,norm_nonneg ((uRef s).1-(uRef s).2)]
  have hp : (3/4:ℝ) ≤ ‖(uRef s).1+(uRef s).2‖ := by
    nlinarith only [hB.2.1,norm_nonneg ((uRef s).1+(uRef s).2)]
  have hGap := CenteredGeometry.points_pair_separation (ξ:=(0:Plane))
    (by norm_num) hz' hw' hm hp i j hij
  change (1/2:ℝ) ≤ ‖rotation (Circle.exp θ) (centralState (uRef s).1 (uRef s).2 i)-
    rotation (Circle.exp θ) (centralState (uRef s).1 (uRef s).2 j)‖
  rw [←map_sub,LinearIsometryEquiv.norm_map]
  exact hGap

/-- The half-radius ordinary separation has a strict, absolute margin in
the actual target tube. No auxiliary derivative radius is compared to ap. -/
theorem target_tube_separation {y ref : Configuration} {ap δtarget : ℝ}
    (hap : ap ≤ 1/2) (hδtarget : δtarget ≤ 1/8)
    (hClose : ‖y-ref‖ ≤ δtarget/2)
    (hRef : ∀ i j : Fin 4,i ≠ j → (1/2:ℝ) ≤ ‖ref i-ref j‖)
    (i j : Fin 4) (hij : i ≠ j) : ap/2 < ‖y i-y j‖ := by
  have hi : ‖y i-ref i‖ ≤ δtarget/2 := (norm_le_pi_norm (y-ref) i).trans hClose
  have hj : ‖y j-ref j‖ ≤ δtarget/2 := (norm_le_pi_norm (y-ref) j).trans hClose
  have he : ref i-ref j=(ref i-y i)+(y i-y j)+(y j-ref j) := by abel
  have hTri := (norm_add_le ((ref i-y i)+(y i-y j)) (y j-ref j)).trans
    (add_le_add (norm_add_le (ref i-y i) (y i-y j)) (le_refl _))
  rw [←he,norm_sub_rev (ref i) (y i)] at hTri
  linarith only [hi,hj,hTri,hRef i j hij,hap,hδtarget]

/-- Convert the actual polynomial carrier, at its original physical age,
back to the raw material radius. The derivative radius is not changed. -/
theorem strict_core_of_prefix {q L B δ T ta S ap Tplus δtarget cstar Cgeometry CArc Cscalar : ℝ}
    {N n : ℕ} {hq₀ : 1 < q} (hδ : 0 ≤ δ) (hT : T ≤ 1)
    (hta : 0 ≤ ta) (hEnd : ta+Scales.tau q L n*S ≤ T)
    (hCscalar : 0 ≤ Cscalar) (hn : n ≤ N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ θ : ℝ)
    (uRef : ℝ → VortexState) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((e ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((e ψ).vorticity)
    (∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) →
    OriginalOrdinaryArcOutgoing.PrefixData q L Tplus ta S δtarget (ap/32) cstar Cgeometry CArc Cscalar
      n uRef θ (e ψ).vorticity μ →
    ∀ s ∈ Icc (0:ℝ) S,
      SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μ n)) (time ta (Scales.tau q L n) s)
        < Scales.d q L n*(ap/64) := by
  dsimp only
  intro hMacro hPrefix s hs
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let τ := Scales.tau q L n
  let d := Scales.d q L n
  let η := Scales.eta q L n
  let t := time ta τ s
  let r := Cscalar*SupportScale.polynomialRadius η (ta/τ+s)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have ht : t ∈ Icc (0:ℝ) T := ⟨add_nonneg hta (mul_nonneg hτ.le hs.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have ht₁ : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT⟩
  have hr : 0 ≤ r := by
    dsimp only [r,SupportScale.polynomialRadius]
    apply mul_nonneg hCscalar
    exact mul_nonneg (Real.rpow_nonneg (Scales.eta_pos q L n).le _)
      (Real.rpow_nonneg (by linarith only [add_nonneg (div_nonneg hta hτ.le) hs.1]) _)
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTags,hProps,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ hT p v hTag ψ hMacro
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop
    (μ n) (μ₀ n) (hTags n) (fun i=>(hProps n hn i).1) (fun i=>(hProps n hn i).2.1)
    (fun i=>(hProps n hn i).2.2.1) (fun i=>(hProps n hn i).2.2.2.1)
    (fun i=>(hProps n hn i).2.2.2.2.1) (fun i=>(hProps n hn i).2.2.2.2.2) (Scales.R L n:Plane)
  have hPhysical (i : Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (μ n i t)) (d*r) → μ n i t x=0 := by
    have hTopNow := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTags n i)
      (hProps n hn i).2.1 t ht₁).1
    apply (SourceCenteredCarrierScalingC1.properties (r:=r) hd hTopNow (hCar t ht n hn i)).2.2.2.mpr
    exact (hPrefix.2.2.2.2.2.2 s hs i).2.2
  have hRaw := (hReg.2.2.2.2.1 t ht₁ (d*r) (mul_nonneg hd.le hr)).mpr hPhysical
  have hSmall : r < ap/64 := by
    simpa only [div_div,show (32:ℝ)*2=64 by norm_num] using hPrefix.2.2.2.2.2.1 s hs
  exact hRaw.trans_lt (mul_lt_mul_of_pos_left hSmall hd)

/-- The original positive entry is fixed before ALL of its available arc
prefixes. The SAME reconstructed phase is used for every tested endpoint. -/
def OnFamily (q L B δ rn ap C c Cfr hStar sEnt Tplus δtarget cstar Cgeometry CArc Cscalar : ℝ)
    (uOut uRef : ℝ → VortexState) (N : ℕ) {hq₀ : 1 < q}
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
      (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)) : Prop :=
  ∀ ψ : ℝ, ∀ (k : ℕ) (hk : k+1 < N),
  let n : Fin (N+1) := ⟨k+1,Nat.lt_succ_of_lt hk⟩
  let τ := Scales.tau q L n
  let d := Scales.d q L n
  let Ω := fun h : Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
  let Z := TransportedCanonicalReference.reference 1 (Ω 1)
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
  ∀ ta tcur Scur : ℝ, 0 < ta → ta ≤ 1 →
  CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tcur Scur n Ω μ → tcur+τ*Scur=ta →
  (∀ t ∈ Icc (0:ℝ) ta,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
    (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
  (∀ t ∈ Icc (0:ℝ) ta,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
  (∀ t ∈ Icc (0:ℝ) ta,core n t ≤ d*(rn/2)) →
  (∀ t ∈ Icc (0:ℝ) ta,(∑ i : Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) →
  unstable q L n (μ 1) ta-unstable q L n (μ 0) ta=hStar →
  CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tcur Scur n Ω μ ∧
  ∃ Φ : ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) ta, axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),
        (Φ t,offset q L n (μ 1) t))) ∧
    InheritedData q L n (μ 1 n) ta C ∧
    ∀ T S : ℝ, 0 < T → T ≤ 1 → 0 ≤ S → S ≤ Tplus → ta+τ*S ≤ T →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(Scales.R L j:Plane)) t ≤ δ*Scales.R L j) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ k,axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ k,core j t ≤ Scales.d q L j*rn) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,k<j → ∀ i l : Fin 4,l≠i →
      (ap/2)*Scales.d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) T,∀ j ≤ N,k<j → core j t ≤ Scales.d q L j*(ap/64)) →
    OriginalOrdinaryArcOutgoing.PrefixData q L Tplus ta S δtarget (ap/32) cstar Cgeometry CArc Cscalar
      n uRef (Φ ta) (Ω 1) (μ 1) ∧
    ∀ s ∈ Icc (0:ℝ) S,core n (time ta τ s) < d*(ap/64) ∧
      ∀ i l : Fin 4,i≠l → d*(ap/2) <
        ‖centers (μ 1 n) i (time ta τ s)-centers (μ 1 n) l (time ta τ s)‖

/-- One auxiliary choice on the GIVEN incoming arc precedes L and every
original cutoff. Entry matching and all inherited rows are derived, rather
than supplied as a desired arc-closeness or normalized moment certificate. -/
theorem exists_threshold {q B δ rn ap C c Cfr hStar sEnt Tplus δtarget Cfloor εref : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hrnmax : rn ≤ ap/64) (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hC : 1 ≤ C) (hTplus : 0 ≤ Tplus) (hTarget : 0 < δtarget)
    (hTargetMax : δtarget ≤ 1/8) (hFloor : 0 ≤ Cfloor)
    (hεref : 0 < εref) (hStarPos : 0 < hStar) (hStarMax : hStar ≤ 1/16)
    (uOut uRef : ℝ → VortexState)
    (hRef : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar εref uRef) :
    ∃ cstar > 0, cstar ≤ 1/8 ∧ ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1,
    ∀ Lrequest : ℝ, ∃ L₀ ≥ Lrequest, 0 ≤ L₀ ∧ ∀ L ≥ L₀,
    Scales.ScaleMarginsAt q L ∧
    ∀ {ε η : ℝ} (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ {N : ℕ} {hq₀ : 1 < q}
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
        (QuietHierarchyEulerParameterFamily.initial q L B p))
      (p : Parameters q L B N)
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
        (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT →
    LowerMatchingData q L B N p uOut eQ eT →
    OnFamily q L B δ rn ap C c Cfr hStar sEnt Tplus δtarget cstar Cgeometry CArc (max Cfloor CArc)
      uOut uRef N eQ p eT := by
  have hrn₁ : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  obtain ⟨δaux,hδaux,cstar,hcstar,hcmax,Cgeometry,hCg,hGeom,η₀,hη₀,hη1,CArc,hCArc,
    entry,hEntry,Larc,hLarc,hFactory⟩ := OriginalOrdinaryArcOutgoing.exists_prefix_threshold
      hq hTplus (neg_neg_of_pos hεref) hap hC hδ hδmax hTarget
      (by positivity : 0 < ap/32) hFloor uRef
      (fun t ht=>(hRef.2.1 t ht).2.1) (fun t ht=>(hRef.2.1 t ht).1)
  obtain ⟨Cmatch,hCmatch,hMatch⟩ := OriginalAbsoluteReceiverIncomingMatch.exists_constant
  obtain ⟨Lentry,hLentry,hEntrySmall⟩ := OriginalAbsoluteReceiverBudget.exists_threshold
    hq hEntry B C Cmatch 0
  refine ⟨cstar,hcstar,hcmax,Cgeometry,hCg,CArc,hCArc,?_⟩
  intro Lrequest
  let L₀ := max Lrequest (max Larc Lentry)
  have hArc₀ : Larc ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hEntry₀ : Lentry ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L₀,le_max_left _ _,hLarc.trans hArc₀,?_⟩
  intro L hL
  obtain ⟨hL8,hScale,hMargins,hEta,hMargin,hGiven⟩ := hFactory L (hArc₀.trans hL)
  refine ⟨hMargins,?_⟩
  intro ε η degrees hNumeric N hq₀ eQ p eT hQuiet hTag hLower
  unfold OnFamily
  intro ψ k hk
  dsimp only
  intro ta tcur Scur hta hta₁ hCurrent hCurrentEnd hPreMacro hPreBox hPreCore hPreVar hCross
  let n : Fin (N+1) := ⟨k+1,Nat.lt_succ_of_lt hk⟩
  let τ := Scales.tau q L n
  let d := Scales.d q L n
  let Ω := fun h : Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ
  have hn : (n:ℕ) < N := hk
  have hnN : (n:ℕ) ≤ N := hn.le
  obtain ⟨hFlow,hΩ,hΩ1,hΩTop,_,hTags,hProps,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) hTag ψ
  have hCurrentPositive : 0 < tcur+τ*Scur := hCurrentEnd.symm ▸ hta
  have hCurrentUnit : tcur+τ*Scur ≤ 1 := hCurrentEnd.symm ▸ hta₁
  have hEntryTime : ta ∈ Icc (0:ℝ) (tcur+τ*Scur) := by
    rw [hCurrentEnd];exact ⟨hta.le,le_rfl⟩
  have hInherited : InheritedData q L n (μ 1 n) ta C :=
    (SelectedCurrentInheritedEntryHelper.selected_current_inherited_at
      hFlow (hTags n) (fun i=>(hProps n hnN i).1) (fun i=>(hProps n hnN i).2.1)
      (fun i=>(hProps n hnN i).2.2.1) (fun i=>(hProps n hnN i).2.2.2.1)
      hCurrent hCurrentPositive hCurrentUnit ta hEntryTime).2
  obtain ⟨Φ,hΦ,hMatchAt⟩ := hMatch (Csched:=0) hq hδ hδmax hrn hrn₁ hC hta hta₁
    degrees hNumeric hQuiet hTag hLower ψ n hn hPreMacro hPreBox hPreCore hPreVar
  have hInitialMatch := hMatchAt ta ⟨hta.le,le_rfl⟩ hStar
    (abs_le.mpr ⟨by linarith only [hStarPos],hStarMax⟩) hCross εref uRef hRef
  have hPaid := (hEntrySmall L (hEntry₀.trans hL) n).2.2
  rw [abs_of_pos hCmatch] at hPaid
  have hClose : ‖(fun i : Fin 4=>center (density d 1 (μ 1 n i ta))-
      SourceRigidResidual.mean (fun j=>center (density d 1 (μ 1 n j ta))))-
      SourceArcCenteredReference.reference (Circle.exp (Φ ta)) uRef 0‖ ≤ entry :=
    hInitialMatch.trans hPaid.le
  refine ⟨hCurrent,Φ,hΦ,hInherited,?_⟩
  intro T S hT hT₁ hS hST hEnd hMacro hLowBox hLowCore hHighGap hHighCore
  have hCar := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT₁ p (uOut 0) hTag ψ hMacro
  obtain ⟨hMom,hRadius,hSep,hSupport⟩ := OriginalFamilyAdjacentRadius.on_original_tags
    hδ.le hT₁ hrn hrnmax hap hapmax p (uOut 0) hTag ψ hMacro hLowBox hLowCore hHighGap hHighCore
  have hInh (i : Fin 4) :
      variance (μ 1 n i ta)+d^2*deficit (Scales.a q L n) (μ 1 n i ta) ≤ C*(Scales.a q L n)^2 ∧
      (∫ x : Plane,μ 1 n i ta x*‖x-center (μ 1 n i ta)‖^24) ≤
        C*d^24*(Scales.eta q L n*(1+ta/τ))^8 ∧
      (∀ᵐ x ∂(volume:Measure Plane),x ∉ Metric.closedBall (center (μ 1 n i ta))
        (d*(C*SupportScale.polynomialRadius (Scales.eta q L n) (ta/τ))) → μ 1 n i ta x=0) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hE,hM,hS⟩ := hInherited i
    exact ⟨hE,hM,hS⟩
  have hSub : Icc ta (ta+τ*S) ⊆ Icc (0:ℝ) T := Icc_subset_Icc hta.le hEnd
  have hPrefix := hGiven N p (uOut 0) eT hTag ψ hT hT₁ hta.le hS hST hnN hEnd
    (fun t ht j hj i=>hCar t (hSub ht) j hj i) (fun _=>ap/2)
    (fun j _=>hRadius j) (fun t ht j hj=>hSep t (hSub ht) j hj)
    (fun t ht j hj=>hSupport t (hSub ht) j hj)
    (fun i=>(hInh i).1) (fun i=>(hInh i).2.1) (fun i=>(hInh i).2.2) (Φ ta) (by
      simpa only [μ,d,if_neg (by decide : (1:Fin 2)≠0),SourceNormalizationExteriorC1.components,
        time,mul_zero,add_zero,ClusterCorrectedTransport.centers,SourceRigidResidual.mean] using hClose)
  have hCore := strict_core_of_prefix hδ.le hT₁ hta.le hEnd
    (hFloor.trans (le_max_left _ _)) hnN p (uOut 0) hTag ψ (Φ ta) uRef hMacro hPrefix
  refine ⟨hPrefix,?_⟩
  intro s hs
  refine ⟨hCore s hs,?_⟩
  let t := time ta τ s
  let y := fun i=>center (density d 1 (μ 1 n i t))
  let yc := fun i=>y i-SourceRigidResidual.mean y
  have ht : t ∈ Icc (0:ℝ) T := ⟨add_nonneg hta.le (mul_nonneg (Scales.tau_pos q L n).le hs.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (Scales.tau_pos q L n).le)).trans hEnd⟩
  have hTube : ‖yc-SourceArcCenteredReference.reference (Circle.exp (Φ ta)) uRef s‖ ≤ δtarget/2 :=
    (hPrefix.2.2.2.2.1 s hs).1
  intro i l hil
  have hGap := target_tube_separation hapmax hTargetMax hTube
    (fun i l hil=>incoming_reference_separation hεref hRef (Φ ta) hs.1 i l hil) i l hil
  have hScaled : yc i-yc l=d⁻¹ • (center (μ 1 n i t)-center (μ 1 n l t)) := by
    have hi : y i=d⁻¹ • center (μ 1 n i t) := (hMom t ht n hnN i).2.2
    have hl : y l=d⁻¹ • center (μ 1 n l t) := (hMom t ht n hnN l).2.2
    calc
      _ = y i-y l := by dsimp only [yc];abel
      _ = _ := by rw [hi,hl,smul_sub]
  rw [hScaled,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (Scales.d_pos q L n)).le] at hGap
  have hh := mul_lt_mul_of_pos_left hGap (Scales.d_pos q L n)
  rw [←mul_assoc,mul_inv_cancel₀ (Scales.d_pos q L n).ne',one_mul] at hh
  exact hh

end EulerLean.Patch.OriginalOrdinaryArcPrefixes
