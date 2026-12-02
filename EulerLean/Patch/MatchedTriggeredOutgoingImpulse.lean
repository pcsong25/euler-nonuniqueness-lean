import EulerLean.Patch.GivenTriggeredOutgoingFullAgeImpulseC1
import EulerLean.Patch.UniformOutgoingPairImpulseRateC1
import EulerLean.Patch.VariableCoreActiveGaps
import EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1
import EulerLean.Scales.OutgoingPairGrowthGuardSmall

/-!
# Joining a positive reference arc to the outgoing impulse estimate

The incoming and outgoing stages use the same finite Euler evolution. The
outgoing stage starts at the crossing found by the arc estimate, with the
rotation and physical patch data inherited from that crossing.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MatchedTriggeredOutgoingImpulse

open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic ClusterCorrectedTransport
open Vortex ConfigurationField SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredOutgoingFullAgeImpulseHelper (FullAgeImpulseData)
open HierarchySourceArcOutgoingInheritedDataUniformC1 (InheritedData)
open scoped ENNReal Topology

/-- Pay the measured entry error and the remote part of the outgoing growth
estimate with a single choice before all indices and outgoing durations. -/
private theorem entry_allowance {q cstar Cgeometry Cvar Tplus Cmatch Cstate Cgrowth
    entryTolerance target : ℝ} (hq : 3 ≤ q) (hc : 0 < cstar) (hgeometry : 0 ≤ Cgeometry)
    (hvar : 0 ≤ Cvar) (hT : 0 < Tplus) (hmatch : 0 < Cmatch) (hstate : 0 < Cstate)
    (hgrowth : 1 ≤ Cgrowth) (hentry : 0 < entryTolerance) (htarget : 0 < target) :
    ∃ threshold > 0, threshold ≤ entryTolerance ∧ ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ n : ℕ, ∀ error : ℝ, error ≤ Cmatch * threshold →
        let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry Cvar n
        let Δ := (error + Tplus * ρ) * Real.exp ((3 / cstar^2) * Tplus)
        let E := max ((Scales.eta q L n)^2) (4 * (Cstate * Δ))
        E ≤ target ∧ E ≤ 1 ∧ Cgrowth * (E + 320 * Scales.h L ^ Scales.beta q) ≤ 1/8 := by
  have hallow : 0 < Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth := by
    unfold Scales.OutgoingPairGrowthGuardSmall.allowance
    positivity
  let cap := min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)
  let factor := 4 * Cstate * Real.exp ((3 / cstar^2) * Tplus)
  let budget := cap / (2 * factor)
  have hcap : 0 < cap := lt_min htarget hallow
  have hfactor : 0 < factor := by dsimp [factor]; positivity
  have hbudget : 0 < budget := div_pos hcap (mul_pos (by norm_num) hfactor)
  refine ⟨min entryTolerance (budget / Cmatch), lt_min hentry (div_pos hbudget hmatch), min_le_left _ _, ?_⟩
  intro Lbase
  obtain ⟨_, hallowOne, Lg, hLg, _, hGrowth⟩ :=
    Scales.OutgoingPairGrowthGuardSmall.exists_threshold hq hgrowth Lbase
  obtain ⟨Lη, hLη, _, hEta⟩ := Scales.SourceEtaSmall.exists_threshold hq hcap Lg
  obtain ⟨L₀, hL₀, hL₀0, hError⟩ :=
    Scales.SourceArcErrorSmall.exists_threshold hq hc hgeometry hvar (div_pos hbudget hT) Lη
  refine ⟨L₀, hLg.trans (hLη.trans hL₀), hL₀0, ?_⟩
  intro L hL n error hmeasured
  dsimp only
  have herr : error ≤ budget := by
    calc
      error ≤ Cmatch * min entryTolerance (budget / Cmatch) := hmeasured
      _ ≤ Cmatch * (budget / Cmatch) := mul_le_mul_of_nonneg_left (min_le_right _ _) hmatch.le
      _ = budget := by field_simp
  have hρ := hError L hL n
  have hremote : Tplus * Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry Cvar n ≤ budget := by
    simpa only [mul_comm Tplus] using ((lt_div_iff₀ hT).mp hρ).le
  have hpaid : 4 * (Cstate * ((error + Tplus * Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry Cvar n) *
      Real.exp ((3 / cstar^2) * Tplus))) ≤ cap := by
    calc
      _ = factor * (error + Tplus * Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry Cvar n) := by
        dsimp only [factor]; ring
      _ ≤ factor * (budget + budget) := mul_le_mul_of_nonneg_left (add_le_add herr hremote) hfactor.le
      _ = cap := by dsimp only [budget]; field_simp; ring
  have hη := hEta L (hL₀.trans hL) n
  have hηsq : (Scales.eta q L n)^2 ≤ cap := by
    calc
      (Scales.eta q L n)^2 = Scales.eta q L n * Scales.eta q L n := pow_two _
      _ ≤ Scales.eta q L n * 1 := mul_le_mul_of_nonneg_left hη.2.2.le hη.1.le
      _ = Scales.eta q L n := mul_one _
      _ ≤ cap := hη.2.1.le
  have hE := max_le hηsq hpaid
  have hEa := hE.trans (min_le_right target _)
  exact ⟨hE.trans (min_le_left _ _), hEa.trans hallowOne,
    (hGrowth L (hLη.trans (hL₀.trans hL))).2.2 _ hEa⟩

/-- Properties of the measured outgoing stage, including its two matching
potentials, growth bounds and interior impulse rate. -/
def OutgoingStageData (q L T tin S rn ap Rpair Cpair Cstar K E : ℝ) (N n : ℕ)
    (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (qrot : Circle) : Prop :=
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    ∃(P02potential:ℝ×Plane→ℝ) (B02:Set Plane) (P13potential:ℝ×Plane→ℝ) (B13:Set Plane),
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.firstPairEquiv i)) un P02potential B02 ∧
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.secondPairEquiv i)) un P13potential B13 ∧
      HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S (tin/τ) (μ n) ν ∧
    0<Md ∧ Md*S≤1 ∧
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ n i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+Md*s) ∧ Em s≤Cstar*(E*(1+s)+Md*(s+s^2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      ‖GeneralPairs.q (y σ)-GeneralPairs.q (z σ)‖≤Cstar*(E+Md*S)*(K+σ) ∧
      (ap<‖GeneralPairs.d₁ (y σ)‖ ∧ ‖GeneralPairs.d₁ (y σ)‖<2) ∧
      (ap<‖GeneralPairs.d₂ (y σ)‖ ∧ ‖GeneralPairs.d₂ (y σ)‖<2) ∧
      3*(K+σ)/8≤‖GeneralPairs.q (y σ)‖ ∧ ‖GeneralPairs.q (y σ)‖<7*(K+σ) ∧
      (K+σ)/4<‖GeneralPairs.q (y σ)‖) ∧
    ∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,
      time tin τ σ∈Ioo (0:ℝ) T→HierarchyOutgoingPairImpulseRateC1.ImpulseRateData q L N nPrev μ tin K σ

/-- A single arc entrance and all outgoing durations contained in the current
physical slab. The hypotheses are initial measurements and provisional
carrier and separation inequalities for the original transported components. -/
def MatchedStagesWith (q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    ap threshold target : ℝ) (uRef : ℝ → VortexState) (qSection : Circle)
    (N : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (P : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Circle → Prop) : Prop :=
  ∀ (k : ℕ) (_hnN : k+1 ≤ N) (T ta : ℝ) (_hT : 0 < T) (_hT1 : T ≤ 1) (_hta : 0 ≤ ta),
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let η := Scales.eta q L n
    let Z := TransportedCanonicalReference.reference T Ω
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ n)
    let Yc := fun s i => centroid (ν i) s - SourceRigidResidual.mean (fun j => centroid (ν j) s)
    ta + τ*Tplus ≤ T →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t + (Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x = 0) →
    ∀ radius : ℕ → ℝ, (∀ j ≤ N, ap ≤ radius j ∧ radius j ≤ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i l : Fin 4, i ≠ l →
      radius j * Scales.d q L j ≤ ‖center (μ j i t) - center (μ j l t)‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (μ j i t)) (radius j * Scales.d q L j / 32) → μ j i t x = 0) →
    (∀ t ∈ Icc (0:ℝ) ta, ∃ a : FullChartSmooth.Parameters,
      a.1 ∈ smallSaddleBox ∧ ‖a.2.2‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density d 1 (μ n i t))) =
        FullChartSmooth.inverseTuple a) →
    (∀ i, variance (μ n i ta) + d^2 * deficit (Scales.a q L n) (μ n i ta) ≤ Cinit*(Scales.a q L n)^2) →
    (∀ i, (∫ x : Plane, μ n i ta x * ‖x-center (μ n i ta)‖^24) ≤ Cinit*d^24*(η*(1+ta/τ))^8) →
    (∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (μ n i ta)) (d*(Cinit*SupportScale.polynomialRadius η (ta/τ))) → μ n i ta x = 0) →
    ∀ (A U V θ : ℝ) (ξ : Plane), (A,U,V) ∈ smallSaddleBox → ‖ξ‖ ≤ 1/16 →
    Yc 0 = CenteredGeometry.configuration A U V θ ξ →
    max (max |A-1| (max |U-hStar| |V|)) ‖ξ‖ ≤ threshold →
    let ref := SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef
    let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+Cinit)) n
    let Δ := (‖Yc 0-ref 0‖ + Tplus*ρ) * Real.exp ((3/cstar^2)*Tplus)
    let E := max (η^2) (4*(Cstate*Δ))
    HierarchySourceArcConcentrationC1.Concentration η (cstar/16) CArc (ta/τ) Tplus ν
      (velocity ta τ d (fun t => canonicalVelocity (Ω t))) ∧
    (∀ s ∈ Icc (0:ℝ) Tplus, Metric.infDist (Yc s)
      (SourceArcSetGeometry.arcSet Tplus (fun z => centralState (uRef z).1 (uRef z).2)) ≤ δarc/2) ∧
    ∃ sout ∈ Ioo (Ta-b) (Ta+b), SourceSectionRadius.radius (Yc sout) = 8*K^2 ∧
      (∃ speed > 0, HasDerivAt (fun s => SourceSectionRadius.radius (Yc s)) speed sout) ∧
      (∀ s ∈ Icc (0:ℝ) (Ta+b), SourceSectionRadius.radius (Yc s) = 8*K^2 → s = sout) ∧
      |sout-Ta| ≤ Ctime*Δ ∧ ‖Yc sout-ref Ta‖ ≤ Cstate*Δ ∧ E ≤ target ∧
      let te := time ta τ sout
      InheritedData q L n (μ n) te CArc ∧
      ∀ S > 0, te + τ*S ≤ T →
        P k T ta sout S E (Circle.exp (θ-0)*qSection)

/-- At the measured section the original stage conclusion consists of the
two actual pair estimates and the impulse estimate from physical time zero. -/
def MatchedStages (q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    rn ap Rpair Cpair Cgrowth threshold target : ℝ) (uRef uOut : ℝ → VortexState)
    (qSection : Circle) (N : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    ap threshold target uRef qSection N Ω μ fun k T ta sout S E rot =>
      let n := k+1
      let te := time ta (Scales.tau q L n) sout
      OutgoingStageData q L T te S rn ap Rpair Cpair Cgrowth K E N n Ω μ uOut rot ∧
        FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ

/-- Apply a proved estimate at the actual section while preserving its
witness, all entrance bounds, the physical patch history and the clocks. -/
theorem MatchedStages.extend {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    rn ap Rpair Cpair Cgrowth threshold target : ℝ} {uRef uOut : ℝ → VortexState}
    {qSection : Circle} {N : ℕ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {P : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Circle → Prop} (hbTa : b < Ta)
    (hMatched : MatchedStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
      rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N Ω μ)
    (hP : ∀ (k : ℕ), k+1 ≤ N → ∀ (T ta sout S E : ℝ) (rot : Circle),
      let n := k+1
      let Z := TransportedCanonicalReference.reference T Ω
      let te := time ta (Scales.tau q L n) sout
      0 < T → T ≤ 1 → 0 ≤ ta → 0 ≤ sout → 0 < S → te+Scales.tau q L n*S ≤ T →
      (Scales.eta q L n)^2 ≤ E → E ≤ target →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z t+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x=0) →
      OutgoingStageData q L T te S rn ap Rpair Cpair Cgrowth K E N n Ω μ uOut rot →
      FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ → P k T ta sout S E rot) :
    MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
      ap threshold target uRef qSection N Ω μ P := by
  intro k hnN T ta hT hT1 hta
  dsimp only
  intro hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V θ ξ hbox hξ hConfig hClose
  have hs := hMatched k hnN T ta hT hT1 hta hArcEnd hMacro radius hRadius hSep hCore
    hChart hEnergy hM24 hSupport A U V θ ξ hbox hξ hConfig hClose
  obtain ⟨hCon,hArc,sout,hband,hcross,htrans,hunique,htime,hstate,hTarget,hInherit,hOut⟩ := hs
  refine ⟨hCon,hArc,sout,hband,hcross,htrans,hunique,htime,hstate,hTarget,hInherit,?_⟩
  intro S hS hEnd
  obtain ⟨hStage,hFull⟩ := hOut S hS hEnd
  exact hP k hnN T ta sout S _ _ hT hT1 hta ((sub_pos.mpr hbTa).trans hband.1).le hS hEnd
    (le_max_left _ _) hTarget hMacro hStage hFull

/-- The section, reference, thresholds and scale are fixed before the cutoff.
The top initialization and every ordinary donor query concern the same
finite triggered family and the same finest initial angle. -/
theorem exists_threshold_with_margins {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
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
          ∀ ψ : ℝ, MatchedStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
            rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (e ψ).vorticity
            (TriggeredHierarchyFiniteTagDataC1.tag (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ) := by
  obtain ⟨Rtop, hRt, _, _, δtop, hδt, _, ηtop, hηt, _, _, Ctop, hCt, hTopFactory⟩ :=
    TriggeredHierarchyTopOutgoingPrefixC1.exists_constants hrn hap hapmax hrnmax
  obtain ⟨δrate, hδr, _, hRateCaps⟩ :=
    UniformOutgoingPairImpulseRateC1.uniform_budget hrn hap hapmax hrnmax
  obtain ⟨K₀, hK₀, hNumbers⟩ := Scales.TriggeredOutgoingInitialParameters.exists_threshold
    hq hap (half_pos hap) (lt_min hδt hδr) hδ hηt hrn B Kbase
  refine ⟨K₀,hK₀,?_⟩
  intro K hKlate
  have hK : 16 ≤ K := (le_max_left _ _).trans (hK₀.trans hKlate)
  obtain ⟨a,ha,uOut,hOut,hA,hV,hU,hC,hR,hDir,C₀,hC₀,hCoeff,hInitial⟩ :=
    TriggeredHierarchyInitialData.exists_source_family K hK
  refine ⟨a,ha,uOut,C₀,hC₀,⟨hOut,hA,hV,hU,hC,hR,hDir,hCoeff,hInitial⟩,?_⟩
  intro hStar Cinit hStar0 hStarSmall hCinit
  obtain ⟨ε,hε,uRef,hIncoming,Ta,hTa,hTaR,_,Tplus,hTplus,b,hb,hbTa,hTaB,
    δarc,hδarc,cstar,hcstar,hcmax,Cgeometry,hCgeometry,hArcGeom,
    ηarc,hηarc,hηarc1,CArc,hCArc,Cmatch,hCmatch,entryTol,hentryTol,Ctime,hCtime,Cstate,hCstate,
    qSection,_,hRotation,_,hOrbit,Larc,_,hArcFactory⟩ :=
    TriggeredFixedArcEntryImpulseHelper.exists_threshold hq hK hStar0 hStarSmall hCinit
      (half_pos hap) hδ hδmax ha uOut hOut hA hV hC hR
  obtain ⟨Rpair,hRp,hRrn,hRap,ηrate,hηr,_,_,Cpair,hCp,hRateByK⟩ := hRateCaps CArc (zero_le_one.trans hCArc)
  obtain ⟨Cgrowth,hCg,hRate⟩ := hRateByK K (ap/2) hK (half_pos hap) (by linarith only [hapmax])
  obtain ⟨Gtop,hGt,hTop⟩ := hTopFactory K hK
  refine ⟨ε,hε,uRef,hIncoming,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTaB,qSection,hRotation,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,hRrn,by linarith only [hRap],Cpair,hCp,Cgrowth,hCg,?_⟩
  intro target htarget
  obtain ⟨threshold,hth,hthTol,hAllowance⟩ := entry_allowance hq hcstar
    (by linarith only [hCgeometry] : 0 ≤ Cgeometry) (by linarith only [hCArc,hCinit] : 0 ≤ 8*(CArc+Cinit))
    (hTa.trans hTplus) hCmatch hCstate hCg hentryTol htarget
  refine ⟨threshold,hth,?_⟩
  intro Lbase
  obtain ⟨_,_,Lg,hLg,_,hGuard⟩ := Scales.OutgoingPairGrowthGuardSmall.exists_threshold hq hCg Lbase
  obtain ⟨Lt,hLt,_,hNum⟩ := hNumbers K hKlate (uOut 0) Gtop hGt (max Lg Larc)
  obtain ⟨Lη,hLη,_,hEta⟩ := Scales.SourceEtaSmall.exists_threshold hq hηr Lt
  obtain ⟨L₀,hL₀,hL₀0,hPaid⟩ := hAllowance Lη
  refine ⟨L₀,hLg.trans ((le_max_left _ _).trans (hLt.trans (hLη.trans hL₀))),hL₀0,?_⟩
  intro L hL
  have hLtL := hLη.trans (hL₀.trans hL)
  obtain ⟨hL8,hScale,hWidth,hηTop,hMacroMargin,hSmall,hCost,hTopGrowth⟩ := hNum L hLtL
  obtain ⟨_,_,hMargins,_,_,hArc⟩ := hArcFactory L ((le_max_right _ _).trans (hLt.trans hLtL))
  have hMacroDAll (n : ℕ) : 2*Scales.d q L n ≤ δ*Scales.R L n := by
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) ‖centralState (uOut 0).1 (uOut 0).2‖)
      (Scales.d_pos q L n).le
    linarith only [hMacroMargin n,hmax,(Scales.a_pos q L n).le,(mul_pos hδ (Scales.R_pos L n)).le]
  have hCoreMargin (n : ℕ) : 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n := by
    have small : 3*rn ≤ 2 := by linarith only [hapmax,hrnmax]
    nlinarith only [mul_le_mul_of_nonneg_left small (Scales.d_pos q L n).le,hMacroDAll n]
  refine ⟨hMargins,⟨hL8,hScale,hSmall,hCoreMargin,(hGuard L ((le_max_left _ _).trans (hLt.trans hLtL))).2.2⟩,?_⟩
  intro N p
  obtain ⟨e,hEvolution,he,hPartition,hFactory,hMoment,hContinuous,hLower⟩ :=
    TriggeredHierarchyEulerParameterFamily.exists_family p (uOut 0) hq
  have hTopStage := hTop hq hL8 hScale hδ hδmax hSmall hWidth (fun j _ => (hηTop j).2.1)
    (hCost.le.trans (min_le_left _ _)) (hTopGrowth N) ha uOut hOut hA hV hU hC hR hDir p hMacroMargin he
  refine ⟨e,⟨hEvolution,he,hPartition,hFactory,hMoment,hContinuous,hLower,hTopStage⟩,?_⟩
  intro ψ k hnN T ta hT hT1 hta
  dsimp only
  intro hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V θ ξ hbox hξ hConfig hClose
  let n := k+1
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let η := Scales.eta q L n
  let Ω := (e ψ).vorticity
  let Ω₀ := TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ
  let μ := TriggeredHierarchyFiniteTagDataC1.tag (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
  let Z := TransportedCanonicalReference.reference T Ω
  let ν := SourceNormalizationExteriorC1.components ta τ d (μ n)
  let Yc := fun s i => centroid (ν i) s - SourceRigidResidual.mean (fun j => centroid (ν j) s)
  let ref := SourceArcCenteredReference.reference (Circle.exp (θ-0)) uRef
  let ρ := Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+Cinit)) n
  let Δ := (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)
  let E := max (η^2) (4*(Cstate*Δ))
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hd : 0 < d := Scales.d_pos q L n
  have hTplus0 : 0 < Tplus := hTa.trans hTplus
  have htaT : ta ≤ T :=
    (le_add_of_nonneg_right (mul_nonneg hτ.le hTplus0.le)).trans hArcEnd
  have hArcClosed : Icc ta (ta+τ*Tplus) ⊆ Icc 0 T := Icc_subset_Icc hta hArcEnd
  have hArcOpen : Ioo ta (ta+τ*Tplus) ⊆ Ioo 0 T := Ioo_subset_Ioo hta hArcEnd
  obtain ⟨hFlow,hTransport,hΩ1,hΩTop,hInitEq,hTags,hProps,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) he ψ
  have hF := hFlow.restrict hT.le hT1
  have htr := hTransport.restrict hT1
  have hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀ :=
    Eventually.of_forall (congrFun hInitEq)
  have hTagsT (j : ℕ) (_hj : j ≤ N) (i : Fin 4) : Flow.ExactTransportOn T (μ j i) (μ₀ j i) (e ψ).flow :=
    (hTags j i).restrict hT1
  have h1 (j : ℕ) (hj : j ≤ N) (i : Fin 4) : MemLp (μ₀ j i) 1 volume := (hProps j hj i).1
  have hTop0 (j : ℕ) (hj : j ≤ N) (i : Fin 4) : MemLp (μ₀ j i) ⊤ volume := (hProps j hj i).2.1
  have hPos (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.2.1
  have hMass (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.2.2.1
  have hCS (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.2.2.2.1
  have hMeas (j : ℕ) (hj : j ≤ N) (i : Fin 4) : AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hProps j hj i).2.2.2.2.2 hT1
  have hZ : Continuous Z := (TransportedCanonicalReference.bounds (q:=3)
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hF htr hΩ1 hΩTop (by simp [Ω₀])).1.continuous
  have hCenters (t : ℝ) (ht : t ∈ Icc ta (ta+τ*Tplus)) (i : Fin 4) :
      center (μ n i t) ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n) := by
    have htT := hArcClosed ht
    have hp := ActiveTransportTransfer.properties_of_original_transport (hF.inverse_at t htT)
      (hTagsT n hnN i t htT) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hPos n hnN i)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTagsT n hnN i) (h1 n hnN i) t htT).1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTagsT n hnN i) (hTop0 n hnN i) t htT).1
      hp.2.1 (hp.2.2.trans (hMass n hnN i)) (mul_pos hδ (Scales.R_pos L n)).le (hMacro t htT n hnN i)).2.2
  let b₀ := fun i : Fin 4 => TriggeredHierarchyInitialData.centers q L B p (uOut 0) ψ
    (⟨n,Nat.lt_succ_of_le hnN⟩,i)
  have hn : n ≤ N := hnN
  have hDisk (i : Fin 4) : μ₀ n i =ᵐ[volume] fun x => DiskDensity.density (Scales.a q L n) (x-b₀ i) :=
    Eventually.of_forall fun x => by
      simp only [b₀,μ₀,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hn,
        TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
        TranslatedDiskLp.density,sub_eq_add_neg]
  have hGaps (t : ℝ) (ht : t ∈ Icc 0 T) :=
    VariableCoreActiveGaps.properties (I:=Iic N) hap (Scales.d q L) radius
      (fun j _ => Scales.d_pos q L j) (fun j hj => (hRadius j hj).1) (fun j hj => (hRadius j hj).2)
      (fun j i => center (μ j i t)) (fun j i => μ j i t)
      (fun j hj i l hl => hSep t ht j hj i l (Finset.ne_of_mem_erase hl).symm) (hCore t ht)
  have hOther (t : ℝ) (ht : t ∈ Ioo 0 T) (j : ℕ) (hj : j ∈ (Finset.range (N+1)).erase n) :=
    (hGaps t (Ioo_subset_Icc_self ht)).1 j (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)))
  have hArcData := hArc (T:=T) (tin:=ta) (n:=n) hT hT1 hta hnN hArcEnd hF htr hΩ1 hΩTop μ μ₀
    hTagsT hInit h1 hTop0 hPos hMass hCS hMeas Z hZ.continuousOn
    (fun t ht => hMacro t (hArcClosed ht)) hCenters b₀ hDisk hEnergy hM24 hSupport
    (fun t ht => hOther t (hArcOpen ht)) A U V θ ξ hbox hξ hConfig (hClose.trans hthTol)
  obtain ⟨hIncomingStage,hTriggeredEntry⟩ := hArcData
  have hMeasured : ‖Yc 0-ref 0‖ ≤ Cmatch*threshold :=
    hIncomingStage.1.trans (mul_le_mul_of_nonneg_left hClose hCmatch.le)
  have hBudget := hPaid L hL n _ hMeasured
  change E ≤ target ∧ E ≤ 1 ∧ Cgrowth*(E+320*Scales.h L^Scales.beta q) ≤ 1/8 at hBudget
  obtain ⟨sout,hband,hcross,⟨speed,hjet,hspeed⟩,hunique,htime,hstate,hRest⟩ := hIncomingStage.2.2.2.2.2.2
  obtain ⟨_,_,_,_,_,hmatch,_,hinherit⟩ := hRest
  let te := time ta τ sout
  have hsout : sout ∈ Icc (0:ℝ) Tplus :=
    ⟨((sub_pos.mpr hbTa).trans hband.1).le,(hband.2.trans hTaB).le⟩
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτ.le hsout.1)
  obtain ⟨hηE,hEv,hEm⟩ := hmatch E le_rfl
  refine ⟨hIncomingStage.2.2.2.2.1,hIncomingStage.2.2.2.2.2.1,
    sout,hband,hcross,⟨speed,hspeed,hjet⟩,hunique,htime,hstate,hBudget.1,hinherit,?_⟩
  intro S hS hEnd
  have hClock := HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=n) hte hS.le hEnd hT1
  have hGrowthSmall : Cgrowth*(E+HierarchyRemoteClockCapsC1.clockCap q L n*S) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl E) hClock.2.1) (zero_le_one.trans hCg)).trans hBudget.2.2
  have hInherited (i : Fin 4) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,energy,moment,carrier⟩ := hinherit i
    exact And.intro energy (And.intro moment carrier)
  have hRad0 : 0 < radius n := hap.trans_le (hRadius n hnN).1
  have hRadiusD : 0 < radius n*d := mul_pos hRad0 hd
  have hmargin : 3*(d*rn)+radius n*d/32 < radius n*d := by
    have hr := (hRadius n hnN).1
    have hh : 3*rn+radius n/32 < radius n := by linarith only [hrnmax,hr,hRad0]
    nlinarith only [mul_lt_mul_of_pos_right hh hd]
  have hMacroD : 2*d ≤ δ*Scales.R L n := hMacroDAll n
  have hrmax : 3*(d*rn) ≤ δ*Scales.R L n := hCoreMargin n
  have hPair (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin 4) (hij : i ≠ j) := hSep t ht n hnN i j hij
  have hPoint (t : ℝ) (ht : t ∈ Ioo 0 T) := by
    have small := mul_le_mul_of_nonneg_right ((half_le_self hap.le).trans (hRadius n hnN).1) hd.le
    exact And.intro (small.trans (hPair t (Ioo_subset_Icc_self ht) 0 2 (by decide)))
      (small.trans (hPair t (Ioo_subset_Icc_self ht) 1 3 (by decide)))
  have hPatch (t : ℝ) (ht : t ∈ Ioo 0 T) (i j : Fin 4) (hij : i ≠ j) :=
    (hGaps t (Ioo_subset_Icc_self ht)).2.1 n hnN i (center (μ n i t))
      (Metric.mem_closedBall_self (by positivity : 0 ≤ radius n*d/4)) j
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  have hDisj : Disjoint ({0,2}:Finset (Fin 4)) {1,3} := by decide
  have hNe (i j : Fin 4) (hi : i ∈ ({0,2}:Finset (Fin 4))) (hj : j ∈ ({1,3}:Finset (Fin 4))) : i ≠ j :=
    fun hij => Finset.disjoint_left.mp hDisj hi (hij ▸ hj)
  have hStages : OutgoingStageData q L T te S rn ap Rpair Cpair Cgrowth K E N n Ω μ uOut
      (Circle.exp (θ-0)*qSection) := hRate hT hT1 hq hL8 hScale hδ hδmax hSmall hmargin hnN hrmax
    hF htr hΩ1 hΩTop μ μ₀ hTagsT hInit h1 hTop0 hPos hMass hCS hMeas hMacro hPoint
    (fun t ht i hi j hj => hPatch t ht i j (hNe i j hi hj))
    (fun t ht i hi j hj => hPatch t ht i j (hNe j i hj hi).symm) hOther
    (fun t ht => hCore t ht n hnN) (fun t ht i hi j hj => hPair t ht i j (hNe i j hi hj))
    te hte hS hEnd hRadiusD hRadiusD (fun t ht => hPair t ht 0 2 (by decide))
    (fun t ht => hPair t ht 1 3 (by decide)) hMacroD b₀ hDisk
    (fun i => (hInherited i).1) (fun i => (hInherited i).2.1) (fun i => (hInherited i).2.2)
    (hEta L (hL₀.trans hL) n).2.1 (hCost.le.trans (min_le_right _ _))
    ha uOut hOut hA hV hU hC hR hDir (Circle.exp (θ-0)*qSection) E hηE hBudget.2.1 hGrowthSmall hEv (by simpa only [te, τ, time, mul_zero, add_zero] using hEm)
  refine ⟨hStages,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRates⟩ := hStages
  apply TriggeredOutgoingFullAgeImpulseHelper.full_age_at hT hT1 hq hL8 hK hta hS hnN p (uOut 0)
    he ψ sout hsout hEnd hTriggeredEntry (hRates k rfl) Z
  · exact fun t ht => hMacro t ⟨ht.1,ht.2.trans htaT⟩
  · intro t ht i
    have htT : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.trans htaT⟩
    have hsmall : radius n*d/32 ≤ d := (hGaps t htT).2.2 n hnN |>.trans (by linarith only [hd])
    exact (hCore t htT n hnN i).mono fun x hx hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hsmall hin))
  · exact hChart

/-- The measured construction with the original stage interface. -/
theorem exists_threshold {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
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
      ∃ Rtop > 0, ∃ Ctop ≥ 1, ∃ Gtop ≥ 1, ∃ Rpair > 0, ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1,
      ∀ target > 0, ∃ threshold > 0, ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧ ∀ L ≥ L₀, Scales.ScaleMarginsAt q L ∧
        ∀ (N : ℕ) (p : Parameters q L B N),
          ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ),
          TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rtop Ctop Gtop K N p uOut
            (hq₁ := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e ∧
          ∀ ψ : ℝ, MatchedStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
            rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (e ψ).vorticity
            (TriggeredHierarchyFiniteTagDataC1.tag (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ) := by
  obtain ⟨K₀,hK₀,hK⟩ := exists_threshold_with_margins hq hrn hap hapmax hrnmax hδ hδmax B Kbase
  refine ⟨K₀,hK₀,?_⟩
  intro K hKK
  obtain ⟨a,ha,u,Cu,hCu,hSource,hOut⟩ := hK K hKK
  refine ⟨a,ha,u,Cu,hCu,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨ε,hε,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,rot,hrot,horbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,_,_,Cpair,hCp,Cgrowth,hCg,hTarget⟩ :=
    hOut hStar0 hStar16 hCi
  refine ⟨ε,hε,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,rot,hrot,horbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,Cpair,hCp,Cgrowth,hCg,?_⟩
  intro target ht
  obtain ⟨threshold,hthreshold,hBase⟩ := hTarget target ht
  refine ⟨threshold,hthreshold,?_⟩
  intro Lbase
  obtain ⟨L₀,hL₀,hL₀0,hL⟩ := hBase Lbase
  exact ⟨L₀,hL₀,hL₀0,fun L hl => ⟨(hL L hl).1,(hL L hl).2.2⟩⟩

end EulerLean.Patch.MatchedTriggeredOutgoingImpulse
