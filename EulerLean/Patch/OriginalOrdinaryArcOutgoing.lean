import EulerLean.Patch.MatchedTriggeredOutgoingImpulse
import EulerLean.Patch.UniformStoppedArcTargetReconciliationC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1

/-! A non-top incoming arc and outgoing extension on GIVEN original tags.
No finite Euler family or finest outgoing orbit is selected here. The genuine
ordinary radius floor is ap/2; its actual carrier remains radius*d/32. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryArcOutgoing
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic ClusterCorrectedTransport
open Vortex ConfigurationField SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredOutgoingFullAgeImpulseHelper (FullAgeImpulseData)
open HierarchySourceArcOutgoingInheritedDataUniformC1 (InheritedData)
open scoped ENNReal Topology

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

def OrdinaryStagesWith (q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    ap threshold target : ℝ) (uRef : ℝ → VortexState) (qSection : Circle)
    (N : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (P : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Circle → Prop) : Prop :=
  ∀ (k : ℕ) (_hnN : k+1 ≤ N) (T ta : ℝ) (_hT : 0 < T) (_hT1 : T ≤ 1) (_hta : 0 ≤ ta),
    let n := k+1
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let η := Scales.eta q L n
    let Z := TransportedCanonicalReference.reference 1 Ω
    let ν := SourceNormalizationExteriorC1.components ta τ d (μ n)
    let Yc := fun s i => centroid (ν i) s - SourceRigidResidual.mean (fun j => centroid (ν j) s)
    ta + τ*Tplus ≤ T →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t + (Scales.R L j : Plane)) (δ*Scales.R L j) → μ j i t x = 0) →
    ∀ radius : ℕ → ℝ, (∀ j ≤ N, ap/2 ≤ radius j ∧ radius j ≤ 1) →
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

def OrdinaryStages (q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    rn ap Rpair Cpair Cgrowth threshold target : ℝ) (uRef uOut : ℝ → VortexState)
    (qSection : Circle) (N : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  OrdinaryStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
    ap threshold target uRef qSection N Ω μ fun k T ta sout S E rot =>
      let n := k+1
      let te := time ta (Scales.tau q L n) sout
      OutgoingStageData q L T te S rn ap Rpair Cpair Cgrowth K E N n Ω μ uOut rot ∧
        FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ

theorem exists_threshold {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
    (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (Kbase : ℝ) :
    ∃ K₀ ≥ max 16 Kbase, ∀ K ≥ K₀, ∀ {a : ℝ}, a < 0 → ∀ uOut : ℝ → VortexState,
      (∀ t ∈ Ioi a, uOut t ∈ Vortex.collisionFree ∧ HasDerivAt uOut (isolatedField (uOut t)) t) →
      Intrinsic.A (uOut 0).1 (uOut 0).2 = 1 → ActualSaddle.V (uOut 0).1 (uOut 0).2 = 0 →
      0 < ActualSaddle.U (uOut 0).1 (uOut 0).2 → 0 < Intrinsic.C (uOut 0).1 (uOut 0).2 →
      Intrinsic.R (uOut 0).1 (uOut 0).2 = 8*K^2 → OutgoingAsymptotics.outDirection uOut = 1 →
      ∀ {hStar Cinit : ℝ}, 0 < hStar → hStar < 1/16 → 1 ≤ Cinit →
      ∃ ε > 0, ∃ uRef : ℝ → VortexState, FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
      ∃ Ta > 0, Intrinsic.R (uRef Ta).1 (uRef Ta).2 = 8*K^2 ∧
      ∃ Tplus > Ta, ∃ b > 0, b < Ta ∧ Ta+b < Tplus ∧ ∃ qSection : Circle,
        RotationNormalization.rotateState qSection (uOut 0) = uRef Ta ∧
        (∀ s ∈ Ioi (max a ((-ε)-Ta)), uRef (Ta+s) = RotationNormalization.rotateState qSection (uOut s)) ∧
      ∃ δarc > 0, ∃ cstar > 0, ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1, ∃ Ctime > 0, ∃ Cstate > 0,
      ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ ap/64 ∧ ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1,
      ∀ target > 0, ∃ threshold > 0, ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧
        ∀ L ≥ L₀, Scales.ScaleMarginsAt q L ∧
        (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
          (∀ n : ℕ, 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n)) ∧
        ∀ (N : ℕ) {B : ℝ} {hq₀ : 1 < q} (p : Parameters q L B N)
          (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)),
          TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) e → ∀ ψ : ℝ,
            OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (e ψ).vorticity
              (TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ) := by
  obtain ⟨δrate,hδr,_,hRateCaps⟩ := UniformOutgoingPairImpulseRateC1.uniform_budget hrn hap hapmax hrnmax
  obtain ⟨K₀,hK₀,hNumbers⟩ := Scales.TriggeredOutgoingInitialParameters.exists_threshold
    hq hap (by positivity : 0 < ap/4) hδr hδ (by norm_num : (0:ℝ) < 1) hrn 0 Kbase
  refine ⟨K₀,hK₀,?_⟩
  intro K hKlate a ha uOut hOut hA hV hU hC hR hDir
  have hK : 16 ≤ K := (le_max_left _ _).trans (hK₀.trans hKlate)
  intro hStar Cinit hStar0 hStarSmall hCinit
  obtain ⟨ε,hε,uRef,hIncoming,Ta,hTa,hTaR,_,Tplus,hTplus,b,hb,hbTa,hTaB,
    δarc,hδarc,cstar,hcstar,hcmax,Cgeometry,hCgeometry,hArcGeom,
    ηarc,hηarc,hηarc1,CArc,hCArc,Cmatch,hCmatch,entryTol,hentryTol,Ctime,hCtime,Cstate,hCstate,
    qSection,_,hRotation,_,hOrbit,Larc,_,hArcFactory⟩ :=
    TriggeredFixedArcEntryImpulseHelper.exists_threshold hq hK hStar0 hStarSmall hCinit
      (by positivity : 0 < ap/4) hδ hδmax ha uOut hOut hA hV hC hR
  obtain ⟨Rpair,hRp,hRrn,hRap,ηrate,hηr,_,_,Cpair,hCp,hRateByK⟩ := hRateCaps CArc (zero_le_one.trans hCArc)
  obtain ⟨Cgrowth,hCg,hRate⟩ := hRateByK K (ap/4) hK (by positivity) (by linarith only [hapmax])
  refine ⟨ε,hε,uRef,hIncoming,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTaB,qSection,hRotation,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rpair,hRp,hRrn,by linarith only [hRap],Cpair,hCp,Cgrowth,hCg,?_⟩
  intro target htarget
  obtain ⟨threshold,hth,hthTol,hAllowance⟩ := entry_allowance hq hcstar
    (by linarith only [hCgeometry] : 0 ≤ Cgeometry) (by linarith only [hCArc,hCinit] : 0 ≤ 8*(CArc+Cinit))
    (hTa.trans hTplus) hCmatch hCstate hCg hentryTol htarget
  refine ⟨threshold,hth,?_⟩
  intro Lbase
  obtain ⟨Lt,hLt,_,hNum⟩ := hNumbers K hKlate (uOut 0) Cgrowth hCg (max Lbase Larc)
  obtain ⟨Lη,hLη,_,hEta⟩ := Scales.SourceEtaSmall.exists_threshold hq hηr Lt
  obtain ⟨L₀,hL₀,hL₀0,hPaid⟩ := hAllowance Lη
  refine ⟨L₀,(le_max_left _ _).trans (hLt.trans (hLη.trans hL₀)),hL₀0,?_⟩
  intro L hL
  have hLtL := hLη.trans (hL₀.trans hL)
  obtain ⟨hL8,hScale,_hWidth,_hηTop,hMacroMargin,hSmall,hCost,_hTopGrowth⟩ := hNum L hLtL
  obtain ⟨_,_,hMargins,_,_,hArc⟩ := hArcFactory L ((le_max_right _ _).trans (hLt.trans hLtL))
  have hMacroDAll (n : ℕ) : 2*Scales.d q L n ≤ δ*Scales.R L n := by
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) ‖centralState (uOut 0).1 (uOut 0).2‖)
      (Scales.d_pos q L n).le
    linarith only [hMacroMargin n,hmax,(Scales.a_pos q L n).le,(mul_pos hδ (Scales.R_pos L n)).le]
  have hCoreMargin (n : ℕ) : 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n := by
    have small : 3*rn ≤ 2 := by linarith only [hapmax,hrnmax]
    nlinarith only [mul_le_mul_of_nonneg_left small (Scales.d_pos q L n).le,hMacroDAll n]
  refine ⟨hMargins,⟨hL8,hScale,hSmall,hCoreMargin⟩,?_⟩
  intro N B hq₀ p e he ψ k hnN T ta hT hT1 hta
  dsimp only
  intro hArcEnd hMacroOne radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V θ ξ hbox hξ hConfig hClose
  let n := k+1
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let η := Scales.eta q L n
  let Ω := (e ψ).vorticity
  let Ω₀ := TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ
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
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hFlow hTransport hΩ1 hΩTop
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
  have hMacro (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
        (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) → μ j i t x=0 := by
    simpa only [Z,Ω,μ,hRef t ht] using hMacroOne t ht j hj i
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
    VariableCoreActiveGaps.properties (I:=Iic N) (half_pos hap) (Scales.d q L) radius
      (fun j _ => Scales.d_pos q L j) (fun j hj => (hRadius j hj).1) (fun j hj => (hRadius j hj).2)
      (fun j i => center (μ j i t)) (fun j i => μ j i t)
      (fun j hj i l hl => hSep t ht j hj i l (Finset.ne_of_mem_erase hl).symm) (hCore t ht)
  simp only [div_div, show (2:ℝ)*2=4 by norm_num] at hGaps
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
  have hRad0 : 0 < radius n := (half_pos hap).trans_le (hRadius n hnN).1
  have hRadiusD : 0 < radius n*d := mul_pos hRad0 hd
  have hmargin : 3*(d*rn)+radius n*d/32 < radius n*d := by
    have hr := (hRadius n hnN).1
    have hh : 3*rn+radius n/32 < radius n := by linarith only [hrnmax,hr,hRad0]
    nlinarith only [mul_lt_mul_of_pos_right hh hd]
  have hMacroD : 2*d ≤ δ*Scales.R L n := hMacroDAll n
  have hrmax : 3*(d*rn) ≤ δ*Scales.R L n := hCoreMargin n
  have hPair (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin 4) (hij : i ≠ j) := hSep t ht n hnN i j hij
  have hPoint (t : ℝ) (ht : t ∈ Ioo 0 T) := by
    have small := mul_le_mul_of_nonneg_right ((by linarith only [hap,(hRadius n hnN).1] : ap/4 ≤ radius n)) hd.le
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
    (hEta L (hL₀.trans hL) n).2.1 (hCost.le)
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


/-- The short stopped arc keeps its original derivative radius, while its
actual support is also bounded by a separately advertised scalar target. -/
def PrefixData (q L Tplus tin S δtarget rTarget cstar Cgeometry CArc Cscalar : ℝ)
    (n : ℕ) (uRef : ℝ → VortexState) (θ : ℝ)
    (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let η := Scales.eta q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let Yc := fun s i => centers ν i s-SourceRigidResidual.mean (fun j => centers ν j s)
  Integrable (LiteralNormSourceSupport.budget (cstar/16) strength ν Vn 0)
    ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
  BddAbove (SourceRotationBudget.instantaneous (cstar/16) ν Vn 0 '' Icc (0:ℝ) S) ∧
  SourceRotationBudget.total S (cstar/16) strength ν Vn 0 <
    HierarchySourceArcDefectC1.allowance cstar Cgeometry Tplus ∧
  HierarchySourceArcConcentrationC1.Concentration η (cstar/16) CArc (tin/τ) S ν un ∧
  (∀ s ∈ Icc (0:ℝ) S,
    ‖Yc s-SourceArcCenteredReference.reference (Circle.exp θ) uRef s‖ ≤ δtarget/2 ∧
    Metric.infDist (Yc s) (SourceArcSetGeometry.arcSet Tplus
      (fun z => centralState (uRef z).1 (uRef z).2)) ≤ δtarget/2) ∧
  (∀ s ∈ Icc (0:ℝ) S,
    Cscalar*SupportScale.polynomialRadius η (tin/τ+s) < rTarget/2) ∧
  ∀ s ∈ Icc (0:ℝ) S, ∀ i,
    variance (ν i s)+deficit η (ν i s) ≤ Cscalar*η^2 ∧
    (∫ x : Plane, ν i s x*‖x-centers ν i s‖^24) ≤ Cscalar*(η*(1+tin/τ+s))^8 ∧
    (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers ν i s)
      (Cscalar*SupportScale.polynomialRadius η (tin/τ+s)) → ν i s x=0)

private theorem bounded_rotation (θ : ℝ) : ∃ θ' ∈ Icc (0:ℝ) (2*Real.pi),
    Circle.exp θ'=Circle.exp θ := by
  let x := Complex.arg (Circle.exp θ : Plane)
  have hx := Complex.neg_pi_lt_arg (Circle.exp θ : Plane)
  have hx' := Complex.arg_le_pi (Circle.exp θ : Plane)
  have he : Circle.exp x=Circle.exp θ := Circle.exp_arg _
  by_cases h0 : 0 ≤ x
  · exact ⟨x,⟨h0,by dsimp only [x]; linarith only [hx',Real.pi_pos]⟩,he⟩
  · refine ⟨x+2*Real.pi,⟨?_,?_⟩,?_⟩
    · dsimp only [x] at *; linarith only [hx,Real.pi_pos]
    · linarith only [lt_of_not_ge h0]
    · rw [Circle.exp_add,Circle.exp_two_pi,mul_one,he]

/-- Fix the given reference and long horizon first. One auxiliary choice and
one all-later scale threshold then work for every cutoff, original family,
entry and short prefix, including zero length. No full arc horizon is assumed. -/
theorem exists_prefix_threshold {q Tplus a ap δ δtarget rTarget Cfloor Cinit : ℝ}
    (hq : 3 ≤ q) (hTplus : 0 ≤ Tplus) (ha : a < 0) (hap : 0 < ap)
    (hCinit : 1 ≤ Cinit) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hTarget : 0 < δtarget) (hrTarget : 0 < rTarget) (hFloor : 0 ≤ Cfloor)
    (uRef : ℝ → VortexState)
    (hu : ∀ t ∈ Ioi a, HasDerivAt uRef (isolatedField (uRef t)) t)
    (hfree : ∀ t ∈ Ioi a, uRef t ∈ Vortex.collisionFree) :
    ∃ δaux > 0, ∃ cstar > 0, cstar ≤ 1/8 ∧ ∃ Cgeometry ≥ 4,
      (∀ y : Configuration, Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun z => centralState (uRef z).1 (uRef z).2)) ≤ 2*δaux →
        (∀ i j : Fin 4, i≠j → 2*cstar ≤ ‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖ ≤ 2*Cgeometry) ∧
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ CArc ≥ 1, ∃ entry > 0, ∃ Larc ≥ 0, ∀ L ≥ Larc,
      Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ Scales.ScaleMarginsAt q L ∧
      (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < η₀ ∧ Scales.eta q L n < 1) ∧
      (∀ n : ℕ, 4*(Scales.d q L n*(cstar/16)) < δ*Scales.R L n) ∧
    ∀ (N : ℕ) {B : ℝ} {hq₀ : 1 < q} (p : Parameters q L B N) (v : VortexState)
      (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀
        (TriggeredHierarchyInitialData.initial q L B p v ψ)),
      TriggeredHierarchyEulerParameterFamily.TagData p v e → ∀ ψ : ℝ,
    ∀ {T tin S : ℝ}, 0 < T → T ≤ 1 → 0 ≤ tin → 0 ≤ S → S ≤ Tplus →
    ∀ {n : ℕ}, n ≤ N → tin+Scales.tau q L n*S ≤ T →
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
      let Ω := (e ψ).vorticity
      let Z := TransportedCanonicalReference.reference 1 Ω
      let d := Scales.d q L n
      let τ := Scales.tau q L n
      let η := Scales.eta q L n
      let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
      let Yc := fun s i => centers ν i s-SourceRigidResidual.mean (fun j => centers ν j s)
      (∀ t ∈ Icc tin (tin+τ*S), ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k i t x=0) →
      ∀ radius : ℕ → ℝ, (∀ k ≤ N, ap/2 ≤ radius k ∧ radius k ≤ 1) →
      (∀ t ∈ Icc tin (tin+τ*S), ∀ k ≤ N, ∀ i j : Fin 4, i≠j →
        radius k*Scales.d q L k ≤ ‖center (μ k i t)-center (μ k j t)‖) →
      (∀ t ∈ Icc tin (tin+τ*S), ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (center (μ k i t)) (radius k*Scales.d q L k/32) → μ k i t x=0) →
      (∀ i, variance (μ n i tin)+d^2*deficit (Scales.a q L n) (μ n i tin) ≤ Cinit*(Scales.a q L n)^2) →
      (∀ i, (∫ x : Plane, μ n i tin x*‖x-center (μ n i tin)‖^24) ≤ Cinit*d^24*(η*(1+tin/τ))^8) →
      (∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ n i tin))
        (d*(Cinit*SupportScale.polynomialRadius η (tin/τ))) → μ n i tin x=0) →
      ∀ θ : ℝ,
        ‖Yc 0-SourceArcCenteredReference.reference (Circle.exp θ) uRef 0‖ ≤ entry →
        PrefixData q L Tplus tin S δtarget rTarget cstar Cgeometry CArc (max Cfloor CArc)
          n uRef θ Ω μ := by
  obtain ⟨δaux,hδaux,cstar,hcstar,hcmax,Cgeometry,hCg,hGeom,η₀,hη₀,hη1,CArc,hCArc,entry,hEntry,
    Larc,hLarc,hAll⟩ := UniformStoppedArcTargetReconciliation.exists_prefix_threshold
      hq hTplus ha hCinit (by positivity : 0 < ap/4) hδ hδmax hTarget hrTarget hFloor uRef hu hfree
  refine ⟨δaux,hδaux,cstar,hcstar,hcmax,Cgeometry,hCg,hGeom,η₀,hη₀,hη1,CArc,hCArc,entry,hEntry,
    Larc,hLarc,?_⟩
  intro L hL
  obtain ⟨hL8,hScale,hMargins,hη,hMargin,hGiven⟩ := hAll L hL
  refine ⟨hL8,hScale,hMargins,hη,hMargin,?_⟩
  intro N B hq₀ p v e hTag ψ T tin S hT hT1 htin hS hST n hnN hEnd
  dsimp only
  intro hMacroOne radius hRadius hSep hCore hEnergy hM24 hSupport θ hClose
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Ω := (e ψ).vorticity
  let Ω₀ := TriggeredHierarchyInitialData.initial q L B p v ψ
  let Z := TransportedCanonicalReference.reference T Ω
  have hτ := Scales.tau_pos q L n
  have hClosed : Icc tin (tin+Scales.tau q L n*S) ⊆ Icc 0 T := Icc_subset_Icc htin hEnd
  obtain ⟨hFlow,hTransport,hΩ1,hΩTop,hInitEq,hTags,hProps,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hFlow hTransport hΩ1 hΩTop
  have hF := hFlow.restrict hT.le hT1
  have htr := hTransport.restrict hT1
  have hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀ :=
    Eventually.of_forall (congrFun hInitEq)
  have hTagsT (j : ℕ) (_hj : j ≤ N) (i : Fin 4) : Flow.ExactTransportOn T (μ j i) (μ₀ j i) (e ψ).flow :=
    (hTags j i).restrict hT1
  have h1 (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).1
  have hTop (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.1
  have hPos (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.2.1
  have hMass (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.2.2.1
  have hCS (j : ℕ) (hj : j ≤ N) (i : Fin 4) := (hProps j hj i).2.2.2.2.1
  have hMeas (j : ℕ) (hj : j ≤ N) (i : Fin 4) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hProps j hj i).2.2.2.2.2 hT1
  have hMacro (t : ℝ) (ht : t ∈ Icc tin (tin+Scales.tau q L n*S)) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
        (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) → μ j i t x=0 := by
    simpa only [Z,Ω,μ,hRef t (hClosed ht)] using hMacroOne t ht j hj i
  have hZ : Continuous Z := (TransportedCanonicalReference.bounds (q:=3)
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hF htr hΩ1 hΩTop (by simp [Ω₀])).1.continuous
  have hCenters (t : ℝ) (ht : t ∈ Icc tin (tin+Scales.tau q L n*S)) (i : Fin 4) := by
    have htT := hClosed ht
    have hp := ActiveTransportTransfer.properties_of_original_transport (hF.inverse_at t htT)
      (hTagsT n hnN i t htT) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hPos n hnN i)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTagsT n hnN i) (h1 n hnN i) t htT).1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTagsT n hnN i) (hTop n hnN i) t htT).1
      hp.2.1 (hp.2.2.trans (hMass n hnN i)) (mul_pos hδ (Scales.R_pos L n)).le (hMacro t ht n hnN i)).2.2
  let b₀ := fun i : Fin 4 => TriggeredHierarchyInitialData.centers q L B p v ψ
    (⟨n,Nat.lt_succ_of_le hnN⟩,i)
  have hDisk (i : Fin 4) : μ₀ n i =ᵐ[volume] fun x => DiskDensity.density (Scales.a q L n) (x-b₀ i) :=
    Eventually.of_forall fun x => by
      simp only [b₀,μ₀,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hnN,
        TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
        TranslatedDiskLp.density,sub_eq_add_neg]
  have hGaps (t : ℝ) (ht : t ∈ Icc tin (tin+Scales.tau q L n*S)) :=
    VariableCoreActiveGaps.properties (I:=Iic N) (half_pos hap) (Scales.d q L) radius
      (fun j _ => Scales.d_pos q L j) (fun j hj => (hRadius j hj).1) (fun j hj => (hRadius j hj).2)
      (fun j i => center (μ j i t)) (fun j i => μ j i t)
      (fun j hj i l hl => hSep t ht j hj i l (Finset.ne_of_mem_erase hl).symm) (hCore t ht)
  simp only [div_div, show (2:ℝ)*2=4 by norm_num] at hGaps
  obtain ⟨θ',hθ',hrot⟩ := bounded_rotation θ
  have hData := hGiven hT hT1 htin hS hST hnN hEnd hF htr hΩ1 hΩTop μ μ₀ hTagsT hInit h1 hTop hPos hMass hCS
    hMeas Z hZ.continuousOn hMacro hCenters b₀ hDisk hEnergy hM24 hSupport
    (fun t ht k hk => (hGaps t (Ioo_subset_Icc_self ht)).1 k
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)))) θ' hθ' (by simpa only [hrot] using hClose)
  simpa only [PrefixData,hrot] using hData

end EulerLean.Patch.OriginalOrdinaryArcOutgoing
