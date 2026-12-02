import EulerLean.Patch.OutgoingMeasuredDiscrepancy
import EulerLean.Patch.CoveredUpperGradientMaterialMeans

/-! The actual section discrepancy and the source error in (5.3)–(5.4).
The growth coefficient and numerical tolerance are chosen before the
cutoff so the literal four-way error can be used on the measured section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.LiteralUpperGradientMaterialMeans
open Set MeasureTheory Euler Vortex ConfigurationField Scales
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse MatchedOutgoingPhysicalGradient
open MatchedOutgoingNeutralEnvelopes PhysicalNeutralGradientTails ActivatedDeepGradientTails
open UpperGradientMaterialMeans TriggeredOutgoingFullAgeImpulseHelper
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- Compute the signed material-mean expansion with the literal section
error under a numerical guard that can be chosen once before all cutoffs. -/
theorem exists_bound {K ap Cp : ℝ} (hK : 16 ≤ K) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hCp : 0 ≤ Cp) :
    ∃ C ≥ 1, ∀ {q L B T δ ta sout S Tplus Cgeometry Ctail rn Rp Cg E a C₀ : ℝ} {N k : ℕ} {hq₀ : 1 < q},
    k+1 ≤ N → 0 < T → T ≤ 1 → 3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L →
    0 < δ → δ ≤ 1/64 → 136*h L^beta q < δ → 0 ≤ ta → 0 ≤ sout → 0 < S →
    time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T →
    0 < rn → 0 < Rp → Rp < 3*rn/4 → Rp ≤ ap/64 → 3*(d q L (k+1)*rn) ≤ δ*R L (k+1) →
    (eta q L (k+1))^2 ≤ E → C*((Cg+1)*E+HierarchyRemoteClockCapsC1.clockCap q L (k+1)*S) ≤ 1/8 →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState), a < 0 →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u →
    ∀ {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ (ψ θ : ℝ) (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ),
      let n := k+1
      let Ω := (e ψ).vorticity
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let τ := tau q L n
      let te := time ta τ sout
      let ζ := OutgoingMeasuredDiscrepancy.entry T q L te n Ω μ u (Circle.exp θ)
      let E' := ζ+(eta q L n)^2
      (∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t N k μQ) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y=0) →
      OutgoingStageData q L T te S rn ap Rp Cp Cg K E N n Ω μ u (Circle.exp θ) →
      FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ →
      0 ≤ ζ ∧ E' ≤ (Cg+1)*E ∧ PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp C K N k Ω μ u
        ta sout S E' (Circle.exp θ) ∧
      (ActivatedCoverage q L δ Ctail K te (te+τ*S) N k Ω μ →
        ∀ v ∈ Icc (0:ℝ) S, Expansion q L E' K Cp C Cgeometry (impulseCoefficient Ctail K) (costCoefficient Ctail K)
          C₀ te N k μ μQ u θ v) := by
  obtain ⟨C,hC,hStage⟩ := OutgoingMeasuredDiscrepancy.exists_growth hK hap hapmax hCp
  refine ⟨C,hC,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry Ctail rn Rp Cg E a C₀ N k hq₀ hk hT hT1 hq hL hScale
    hδ hδmax hSmall hta hsout hS hEnd hrn hRp hRrn hRap hMargin hE hBudget p u ha hSource e he ψ θ μQ
  dsimp only
  intro hQuiet hMacro hOld hFull
  let τ := tau q L (k+1)
  let te := time ta τ sout
  let M := HierarchyRemoteClockCapsC1.clockCap q L (k+1)
  let ζ := OutgoingMeasuredDiscrepancy.entry T q L te (k+1) (e ψ).vorticity
    (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) u (Circle.exp θ)
  let E' := ζ+(eta q L (k+1))^2
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
  obtain ⟨hζ,hEntry,hLiteral⟩ := hStage hk hT hT1 hq hL hScale hδ hδmax hSmall hte hS.le hEnd
    hrn hRp hRrn hRap hMargin p u ha hSource he ψ (Circle.exp θ) hMacro hOld
  have hCap : E' ≤ (Cg+1)*E := (add_le_add hEntry hE).trans_eq (by ring)
  have hBudget' : C*(E'+M*S) ≤ 1/8 := (mul_le_mul_of_nonneg_left (add_le_add hCap le_rfl) (zero_le_one.trans hC)).trans hBudget
  have hη : (eta q L (k+1))^2 ≤ E' := le_add_of_nonneg_left hζ
  have hRaw := MatchedOutgoingPhysicalGradient.physical_on_stage hk hT hT1 hq hL hScale hδ hδmax hSmall
    hta hsout hS hEnd hK hC hCp hη hBudget' hRp hRrn hRap hapmax hMargin ha u hSource p he ψ (Circle.exp θ)
    hLiteral hFull hMacro
  refine ⟨hζ,hCap,hRaw,?_⟩
  intro hCover
  have hM0 : 0 ≤ M := (HierarchyRemoteClockCapsC1.stage_duration hte hS.le hEnd hT1).1.le
  have hE0 : 0 ≤ E' := (sq_nonneg _).trans hη
  have hLen := mul_nonneg hM0 hS.le
  have hE1 : E' ≤ 1 := (le_add_of_nonneg_right hLen).trans
    ((le_mul_of_one_le_left (add_nonneg hE0 hLen) hC).trans (hBudget'.trans (by norm_num)))
  exact CoveredUpperGradientMaterialMeans.on_interval hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS
    hEnd hK hCp (zero_le_one.trans hC) hη hE1 p u ha hSource he ψ θ μQ hQuiet hRaw hMacro hCover

/-- All constants in the literal-error comparison are chosen before the
large scale and the cutoffs. At the top the literal discrepancy vanishes.
At a later measured section the chosen entry tolerance pays the discrepancy
and the full donor-clock cost on every available outgoing duration. -/
theorem exists_family {q Cfr hQuietCap c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hQuietCap0:0≤hQuietCap)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees : Finset ℕ) (Lbase Kbase : ℝ) :
    ∃ B : ℝ, ∃ CQ ≥ 1, ∃ Rp > 0, Rp < 3*rn/4 ∧ Rp ≤ ap/64 ∧ ∃ Cp ≥ 1,
    ∃ K₀ ≥ max 16 Kbase, ∀ K ≥ K₀, ∃ Cg ≥ 1, ∃ a < 0, ∃ uOut : ℝ → VortexState, ∃ C₀ > 0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ uOut ∧
      ∀ {hStar Cinit : ℝ}, 0 < hStar → hStar < 1/16 → 1 ≤ Cinit →
      ∃ ε > 0, ∃ uRef : ℝ → VortexState, FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
      ∃ Ta > 0, Intrinsic.R (uRef Ta).1 (uRef Ta).2 = 8*K^2 ∧
      ∃ Tplus > Ta, ∃ b > 0, b < Ta ∧ Ta+b < Tplus ∧ ∃ qSection : Circle,
        RotationNormalization.rotateState qSection (uOut 0) = uRef Ta ∧
        (∀ s ∈ Ioi (max a ((-ε)-Ta)), uRef (Ta+s) = RotationNormalization.rotateState qSection (uOut s)) ∧
      ∃ δarc > 0, ∃ cstar > 0, ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1, ∃ Ctime > 0, ∃ Cstate > 0,
      ∃ Rtop > 0, ∃ Ctop ≥ 1, ∃ Gtop ≥ 1, ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ ap/64 ∧ ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1, ∃ Cliteral ≥ 1,
      ∀ target > 0, ∃ threshold > 0, ∀ Lrequest : ℝ, ∃ L ≥ max Lbase Lrequest, Scales.ScaleMarginsAt q L ∧
        (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
          (∀ n : ℕ, 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n) ∧
          ∀ err ≤ Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth,
            Cgrowth*(err+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
        ∀ N : ℕ,
          ∃ eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (QuietHierarchyEulerParameterFamily.initial q L B p),
          ∃ p : Parameters q L B N, QuietData q L B δ rn CQ N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ p ∧
          (∀ n ≤ N, ∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t N n
            (QuietHierarchyInitialCarrier.tag (hq:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ p)) ∧
          ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ),
          TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rtop Ctop Gtop K N p uOut
            (hq₁ := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e ∧
          LowerMatchingData q L B N p uOut (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ e ∧
          ∀ ψ : ℝ,
            let Ω := (e ψ).vorticity
            let μ := TriggeredHierarchyFiniteTagDataC1.tag
              (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ
            ChosenScaleDeepPrefix.Prefix q L K δ N μ Ω ∧
            (∀ k : ℕ, N=k+1 → CoveredUpperGradientMaterialMeans.InitialExpansion q L δ rn ap Rp Cp Cg K C₀ k Ω μ
              (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ ∧ ∀ T > 0, T ≤ 1 →
                OutgoingMeasuredDiscrepancy.entry T q L 0 N Ω μ uOut (Circle.exp ψ)=0) ∧
            MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              ap threshold (min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)) uRef qSection N Ω μ
              fun k T ta sout S E rot =>
                PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrowth K N k Ω μ uOut ta sout S E rot ∧
                ∀ θ : ℝ, rot=Circle.exp θ →
                  let τ := tau q L (k+1)
                  let te := time ta τ sout
                  let ζ := OutgoingMeasuredDiscrepancy.entry T q L te (k+1) Ω μ uOut (Circle.exp θ)
                  let E' := ζ+(eta q L (k+1))^2
                  0 ≤ ζ ∧ E' ≤ target ∧ PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cliteral K
                    N k Ω μ uOut ta sout S E' (Circle.exp θ) ∧
                  (ActivatedCoverage q L δ Cgeometry K te (te+τ*S) N k Ω μ →
                    ∀ v ∈ Icc (0:ℝ) S, Expansion q L E' K Cpair Cliteral Cgeometry (impulseCoefficient Cgeometry K)
                      (costCoefficient Cgeometry K) C₀ te N k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut θ v) := by
  obtain ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,hOuter⟩ := CoveredUpperGradientMaterialMeans.exists_family
    hq hCfr hQuietCap0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase Kbase
  refine ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,?_⟩
  intro K hK
  have hK16 : 16 ≤ K := (le_max_left _ _).trans (hK₀.trans hK)
  obtain ⟨Cg,hCg,a,ha,u,C₀,hC₀,hSource,hSections⟩ := hOuter K hK
  refine ⟨Cg,hCg,a,ha,u,C₀,hC₀,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,hTarget⟩ :=
    hSections hStar0 hStar16 hCi
  obtain ⟨Clit,hLit,hBound⟩ := exists_bound hK16 hap hapmax (zero_le_one.trans hCpair)
  refine ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,Clit,hLit,?_⟩
  intro target htarget
  let cap := min target (OutgoingPairGrowthGuardSmall.allowance Clit)
  let small := cap/(Cgrow+1)
  have hCap : 0 < cap := lt_min htarget (OutgoingPairGrowthGuardSmall.exists_threshold hq hLit 0).1
  have hCpos : 0 < Cgrow+1 := by linarith only [hGrow]
  have hSmall : 0 < small := div_pos hCap hCpos
  have hSmallCap : small ≤ cap := div_le_self hCap.le (by linarith only [hGrow])
  have hRebudget {z : ℝ} (hz : z ≤ min small (OutgoingPairGrowthGuardSmall.allowance Cgrow)) :
      (Cgrow+1)*z ≤ cap := (mul_le_mul_of_nonneg_left (hz.trans (min_le_left _ _)) hCpos.le).trans_eq (by
        dsimp only [small]; field_simp)
  obtain ⟨threshold,hTh,hLate⟩ := hTarget small hSmall
  refine ⟨threshold,hTh,?_⟩
  intro Lrequest
  obtain ⟨_,_,Lt,hLt,_,hAfter⟩ := OutgoingPairGrowthGuardSmall.exists_threshold hq hLit Lrequest
  obtain ⟨L,hL,hMargins,hNum,hFamily⟩ := hLate Lt
  have hNumLit := (hAfter L ((le_max_right _ _).trans hL)).2.2
  refine ⟨L,(max_le_max_left Lbase hLt).trans hL,hMargins,hNum,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,hHistory⟩ := hFamily N
  refine ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,?_⟩
  intro ψ
  obtain ⟨hPrefix,hTop,hMeasured⟩ := hHistory ψ
  refine ⟨hPrefix,?_,?_⟩
  · intro k hk
    exact ⟨hTop k hk,fun T hT hT1 => OutgoingMeasuredDiscrepancy.top_entry_eq_zero hT hT1 p u hPrimitive.2.1 ψ⟩
  · intro k hk T ta hT hT1 hta
    dsimp only
    intro hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V φ ξ hBox hξ hConfig hClose
    obtain ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget,hInherit,hOut⟩ :=
      hMeasured k hk T ta hT hT1 hta hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport
        A U V φ ξ hBox hξ hConfig hClose
    have hCapHere := hRebudget hTarget
    have hTarget' := hTarget.trans (min_le_min_right _ (hSmallCap.trans (min_le_left _ _)))
    refine ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget',hInherit,?_⟩
    intro S hS hEnd
    have hPhys := (hOut S hS hEnd).1
    refine ⟨hPhys,?_⟩
    intro θ hθ
    have hsout := ((sub_pos.mpr hbTa).trans hBand.1).le
    have hte := add_nonneg hta (mul_nonneg (tau_pos q L (k+1)).le hsout)
    have hMS := (HierarchyRemoteClockCapsC1.stage_duration hte hS.le hEnd hT1).2.1
    have hBudget := (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMS) (zero_le_one.trans hLit)).trans
      (hNumLit _ (hCapHere.trans (min_le_right _ _)))
    obtain ⟨hζ,hE',hPhys',hExp⟩ := hBound (Ctail:=Cgeometry) hk hT hT1 hq hNum.1 hNum.2.1 hδ hδmax hNum.2.2.1
      hta hsout hS hEnd hrn hRpair hPairRn hPairAp (hNum.2.2.2.1 (k+1)) (le_max_left _ _) hBudget p u ha
      hSource hPrimitive.2.1 ψ θ _ (hQuiet k ((Nat.le_succ _).trans hk)) hMacro
      (by simpa only [hθ] using hPhys.1) hPhys.2.1
    exact ⟨hζ,hE'.trans (hCapHere.trans (min_le_left _ _)),hPhys',hExp⟩

end EulerLean.Patch.LiteralUpperGradientMaterialMeans
