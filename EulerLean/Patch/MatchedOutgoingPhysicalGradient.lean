import EulerLean.Patch.OutgoingReceiverGradientModelC1

/-! Pages 40–45. Express the receiver-normalized derivative of the actual
adjacent donor through its canonical velocity in physical coordinates. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MatchedOutgoingPhysicalGradient
open Set MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField
open SourceNormalizationJetsC1 TriggeredOutgoingFullAgeImpulseHelper KernelGradient RemoteGradient
open MatchedTriggeredOutgoingImpulse OutgoingReceiverGradientModelHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- The two genuine derivatives agree after multiplication by the receiver
clock d²/ΓR. The physical density uses donor circulation ΓD and the four
unit-mass components use the receiver length for their change of variables. -/
private theorem physical_jet {d ΓR ΓD : ℝ} (hd : 0 < d) (hΓ : 0 < ΓR)
    (μ : Fin 4 → Plane → ℝ) (h1 : ∀ i, MemLp (μ i) 1 volume) (h3 : ∀ i, MemLp (μ i) 3 volume)
    (X : Plane) :
    let γ := ΓD/ΓR
    let ω := ClusterEnergy.vorticity (fun i => ΓD * strength i) μ
    let ν := ClusterEnergy.vorticity (fun i => γ * strength i) (fun i => density d 1 (μ i))
    DifferentiableAt ℝ (canonicalVelocity ν) (d⁻¹ • X) →
      HasFDerivAt (canonicalVelocity ω) (fderiv ℝ (canonicalVelocity ω) X) X ∧
      fderiv ℝ (canonicalVelocity ν) (d⁻¹ • X) = (d^2/ΓR) • fderiv ℝ (canonicalVelocity ω) X := by
  dsimp only
  let γ := ΓD/ΓR
  let ν := ClusterEnergy.vorticity (fun i => γ*strength i) (fun i => density d 1 (μ i))
  let ω := ClusterEnergy.vorticity (fun i => ΓD*strength i) μ
  intro hNorm
  change DifferentiableAt ℝ (canonicalVelocity ν) (d⁻¹ • X) at hNorm
  have hw : (fun i => ΓR*(γ*strength i)) = (fun i => ΓD*strength i) := by
    funext i
    dsimp only [γ]
    field_simp
  have hF (y : Plane) : canonicalVelocity ν y = (d/ΓR) • canonicalVelocity ω (d • y) := by
    have h := SourceNormalizationExteriorC1.canonical_cluster hd hΓ (fun i => γ*strength i) μ h1 h3 y
    rw [hw] at h
    exact h.2.2
  have hinv (x : Plane) : d • (d⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hBack : canonicalVelocity ω = fun x : Plane => (ΓR/d) • canonicalVelocity ν (d⁻¹ • x) := by
    funext x
    rw [hF,hinv,smul_smul,show ΓR/d*(d/ΓR)=1 by field_simp,one_smul]
  have hD : DifferentiableAt ℝ (canonicalVelocity ω) X := by
    rw [hBack]
    exact (hNorm.comp X ((hasFDerivAt_id X).const_smul d⁻¹).differentiableAt).const_smul (ΓR/d)
  refine ⟨hD.hasFDerivAt,?_⟩
  change fderiv ℝ (canonicalVelocity ν) (d⁻¹ • X) = (d^2/ΓR) • fderiv ℝ (canonicalVelocity ω) X
  rw [funext hF]
  change fderiv ℝ ((d/ΓR) • (fun y : Plane => canonicalVelocity ω (d • y))) (d⁻¹ • X) = _
  rw [fderiv_const_smul_field]
  change (d/ΓR) • fderiv ℝ (fun y : Plane => canonicalVelocity ω (d • y)) (d⁻¹ • X) = _
  rw [fderiv_comp_smul (𝕜:=ℝ) (f:=canonicalVelocity ω) d,hinv,smul_smul]
  congr 1
  ring

/-- The original stage and its signed velocity-gradient estimate in the
physical coordinates of the given finite Euler family. -/
def PhysicalStageEstimate (T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K : ℝ)
    (N k : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (ta sout S E : ℝ) (rot : Circle) : Prop :=
  let n := k+1
  let τD := Scales.tau q L n
  let τR := Scales.tau q L k
  let te := time ta τD sout
  let dR := Scales.d q L k
  let σ := Scales.sigma q L k
  let γ := Scales.Gamma q L n/Scales.Gamma q L k
  let r := Scales.timeRatio q L k
  let Z := TransportedCanonicalReference.reference T Ω
  let cExt := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) te
  let Cmom := (6*K+10)*Cgrow+2*Cpair
  let Cabs := 19200*K^2+2048*Cpair*(5*K+1)
  OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N n Ω μ u rot ∧
  FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ ∧
  ∀ v ∈ Icc (0:ℝ) S, ∀ X ∈ Metric.closedBall (Z (time te τD v)+(Scales.R L k : Plane)) (2*δ*Scales.R L k),
    let t := time te τD v
    let s := r*v
    let z := dR⁻¹ • X-dR⁻¹ • cExt t
    let D := ‖z‖
    let V := canonicalVelocity (ClusterEnergy.vorticity (fun i => Scales.Gamma q L n*strength i) (fun i => μ n i t))
    let Vn := canonicalVelocity (ClusterEnergy.vorticity (fun i => γ*strength i) (fun i => density dR 1 (μ n i t)))
    let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r (Complex.arg (rot : Plane)) s)
    let rem := Cabs*(σ+(γ/σ)*s)/D*((r+s)+r*(Scales.eta q L n)^2)
    let mom := 6*Cmom*(E*(r+s)+320*(τR*Scales.h L^Scales.beta q)*(r*s+s^2))
    let age := t/τR
    let imp := 1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L k)^2*(r*age+age^2)
    ReceiverGradientModelData T q L δ te K Cmom Cpair Rpair Cabs E v k Ω μ u rot X ∧
      HasFDerivAt V (fderiv ℝ V X) X ∧ fderiv ℝ Vn (dR⁻¹ • X) = τR • fderiv ℝ V X ∧
      0 < D ∧ γ^2/D^4 ≤ 16*Scales.epsilon q L k ∧
      ‖τR • fderiv ℝ V X-Q‖/(γ^2/D^4) ≤ rem+mom+imp ∧
      ‖τR • fderiv ℝ V X-Q‖/Scales.epsilon q L k ≤ 16*(rem+mom+imp)

theorem physical_on_stage {q L B T δ ta sout S Tplus Cgeometry rn ap Rpair Cpair Cgrow K E a C₀ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hnN : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*Scales.h L^Scales.beta q < δ)
    (hta : 0 ≤ ta) (hsout : 0 ≤ sout) (hS : 0 < S)
    (hEnd : time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S ≤ T)
    (hK : 16 ≤ K) (hCg : 1 ≤ Cgrow) (hCp : 0 ≤ Cpair) (hEta : (Scales.eta q L (k+1))^2 ≤ E)
    (hGrowthSmall : Cgrow*(E+HierarchyRemoteClockCapsC1.clockCap q L (k+1)*S) ≤ 1/8)
    (hR : 0 < Rpair) (hRrn : Rpair < 3*rn/4) (hRap : Rpair ≤ ap/64) (hap : ap ≤ 1/2)
    (hMargin : 3*(Scales.d q L (k+1)*rn) ≤ δ*Scales.R L (k+1)) (ha : a < 0) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) (rot : Circle) :
    let n := k+1
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Ω := (e ψ).vorticity
    let Z := TransportedCanonicalReference.reference T Ω
    let te := time ta (Scales.tau q L n) sout
    OutgoingStageData q L T te S rn ap Rpair Cpair Cgrow K E N n Ω μ u rot →
    FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x=0) →
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K N k Ω μ u ta sout S E rot := by
  dsimp only
  intro hStage hFull hMacro
  have hAll := signed_model_on_matched_stage hnN hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS
    hEnd hK hCg hCp hEta hGrowthSmall hR hRrn hRap hap hMargin ha u hSource p he ψ rot hStage hFull hMacro
  refine ⟨hStage,hFull,?_⟩
  intro v hv X hX
  obtain ⟨hModel,hD,hCmp,hA,hF⟩ := hAll v hv X hX
  let n := k+1
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let τD := Scales.tau q L n
  let t := time (time ta τD sout) τD v
  have hτ := Scales.tau_pos q L n
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (add_nonneg hta (mul_nonneg hτ.le hsout)) (mul_nonneg hτ.le hv.1),
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd).trans hT1⟩
  obtain ⟨hFlow,_,_,_,_,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hNow (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties (by norm_num : (0:ℝ)<1)
    hFlow (hTags n i) (hProps n hnN i).1 (hProps n hnN i).2.1 (hProps n hnN i).2.2.1
    (hProps n hnN i).2.2.2.1 ht
  have hL3 (i : Fin 4) : MemLp (μ n i t) 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top (hNow i).1 (hNow i).2.1 (by norm_num : (1:ℝ) ≤ 3)
  have hSharp := hModel.1.2.2.2.2.2.1
  have hJet := physical_jet (ΓD:=Scales.Gamma q L n) (Scales.d_pos q L k) (Scales.Gamma_pos q L k)
    (fun i => μ n i t) (fun i => (hNow i).1) hL3 X hSharp.1.2.2.2.2.2.2.1.differentiableAt
  let dR := Scales.d q L k
  let γ := Scales.Gamma q L n/Scales.Gamma q L k
  let r := Scales.timeRatio q L k
  let z := dR⁻¹ • X-dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference T (e ψ).vorticity
    (Scales.Gamma q L n) (μ n) (time ta τD sout) t
  let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r (Complex.arg (rot : Plane)) (r*v))
  refine ⟨hModel,hJet.1,hJet.2,hD,hCmp,?_,?_⟩
  · exact (congrArg (fun G => ‖G-Q‖/(γ^2/‖z‖^4)) hJet.2.symm).le.trans hA
  · exact (congrArg (fun G => ‖G-Q‖/Scales.epsilon q L k) hJet.2.symm).le.trans hF


/-- The finite Euler family, measured section and its physical signed
gradient. All radius and growth margins follow from one choice of scale
before the cutoff and the histories. -/
theorem exists_family {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
    (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (B Kbase : ℝ) :
    ∃ K₀ ≥ max 16 Kbase, ∀ K ≥ K₀, ∃ a < 0, ∃ uOut : ℝ → VortexState, ∃ C₀ > 0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ uOut ∧
      ∀ {hStar Cinit : ℝ}, 0 < hStar → hStar < 1/16 → 1 ≤ Cinit →
      ∃ ε > 0, ∃ uRef : ℝ → VortexState, FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
      ∃ Ta > 0, Intrinsic.R (uRef Ta).1 (uRef Ta).2 = 8*K^2 ∧
      ∃ Tplus > Ta, ∃ b > 0, b < Ta ∧ Ta+b < Tplus ∧ ∃ qSection : Circle,
        RotationNormalization.rotateState qSection (uOut 0) = uRef Ta ∧
        (∀ s ∈ Ioi (max a ((-ε)-Ta)), uRef (Ta+s) = RotationNormalization.rotateState qSection (uOut s)) ∧
      ∃ δarc > 0, ∃ cstar > 0, ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1, ∃ Ctime > 0, ∃ Cstate > 0,
      ∃ Rtop > 0, ∃ Ctop ≥ 1, ∃ Gtop ≥ 1, ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ ap/64 ∧ ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1,
      ∀ target > 0, ∃ threshold > 0, ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧ ∀ L ≥ L₀, Scales.ScaleMarginsAt q L ∧
        (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
          (∀ n : ℕ, 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n) ∧
          ∀ err ≤ Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth,
            Cgrowth*(err+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
        ∀ (N : ℕ) (p : Parameters q L B N),
          ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ),
          TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rtop Ctop Gtop K N p uOut
            (hq₁ := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e ∧
          ∀ ψ : ℝ,
            let Ω := (e ψ).vorticity
            let μ := TriggeredHierarchyFiniteTagDataC1.tag
              (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ
            MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              ap threshold (min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)) uRef qSection N Ω μ
              fun k T ta sout S E rot =>
                PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrowth K N k Ω μ uOut ta sout S E rot := by
  obtain ⟨K₀,hK₀,hFamily⟩ := exists_threshold_with_margins hq hrn hap hapmax hrnmax hδ hδmax B Kbase
  refine ⟨K₀,hK₀,?_⟩
  intro K hKK
  have hK : 16 ≤ K := (le_max_left _ _).trans (hK₀.trans hKK)
  obtain ⟨a,ha,u,Cu,hCu,hSource,hOut⟩ := hFamily K hKK
  refine ⟨a,ha,u,Cu,hCu,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨ε,hε,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,qSection,hrot,horbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,hRrn,hRap,Cpair,hCp,Cgrow,hCg,hTarget⟩ :=
    hOut hStar0 hStar16 hCi
  refine ⟨ε,hε,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,qSection,hrot,horbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,hRrn,hRap,Cpair,hCp,Cgrow,hCg,?_⟩
  intro target htarget
  let cap := min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrow)
  have hp : 0 < Scales.OutgoingPairGrowthGuardSmall.allowance Cgrow := by
    unfold Scales.OutgoingPairGrowthGuardSmall.allowance
    positivity
  obtain ⟨threshold,hthreshold,hBase⟩ := hTarget cap (lt_min htarget hp)
  refine ⟨threshold,hthreshold,?_⟩
  intro Lbase
  obtain ⟨L₀,hL₀,hL₀0,hL⟩ := hBase Lbase
  refine ⟨L₀,hL₀,hL₀0,?_⟩
  intro L hl
  obtain ⟨hMargins,hNumeric,hData⟩ := hL L hl
  obtain ⟨hL8,hScale,hSmall,hCoreMargin,hGuard⟩ := hNumeric
  refine ⟨hMargins,⟨hL8,hScale,hSmall,hCoreMargin,hGuard⟩,?_⟩
  intro N p
  obtain ⟨e,hTop,hMatched⟩ := hData N p
  refine ⟨e,hTop,?_⟩
  intro ψ
  apply (hMatched ψ).extend hbTa
  intro k hnN T ta sout S E rot
  dsimp only
  intro hT hT1 hta hsout hS hEnd hEta hCap hMacro hStage hFull
  have hte := add_nonneg hta (mul_nonneg (Scales.tau_pos q L (k+1)).le hsout)
  have hClock := (HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=k+1) hte hS.le hEnd hT1).2.1
  have hGrowth := (mul_le_mul_of_nonneg_left (add_le_add (le_refl E) hClock) (zero_le_one.trans hCg)).trans
    (hGuard E (hCap.trans (min_le_right _ _)))
  exact physical_on_stage hnN hT hT1 hq hL8 hScale hδ hδmax hSmall hta hsout hS hEnd
    hK hCg (zero_le_one.trans hCp) hEta hGrowth hRp hRrn hRap hapmax (hCoreMargin (k+1)) ha u
    hSource p hTop.2.1 ψ rot hStage hFull hMacro

end EulerLean.Patch.MatchedOutgoingPhysicalGradient
