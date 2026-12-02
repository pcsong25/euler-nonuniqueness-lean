import EulerLean.Patch.OriginalReceiverSignedPrefix

/-! One finite Euler family with its true quiet lifts, measured sections
and signed rigid-frame material forcing on every covered receiver prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PreparedReceiverSignedProjection
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CorrectedEnergyStatic SourceNormalizationJetsC1 ReceiverCoefficient SignedCoefficient
open HierarchyQuietSelectedTriggeredInitializationC1 MatchedTriggeredOutgoingImpulse MatchedOutgoingPhysicalGradient
open ActivatedDeepGradientTails PhysicalNeutralGradientTails UpperGradientMaterialMeans MatchedOutgoingNeutralEnvelopes
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The operator tolerance, quiet lifts and scale all belong to the
original family. The same event furnishes the outgoing angle and the
time used for both material gradients. -/
theorem exists_family {Csched Uboot : ℝ} (hCs : 0 ≤ Csched) (hBoot : 0 ≤ Uboot) {q Cfr hQuietCap c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hQuietCap0:0≤hQuietCap)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees : Finset ℕ) (Lbase Kbase : ℝ) :
    ∃ sEnt > 0, ∃ M > 0, ∃ ccut > 0, M*ccut < 1/4 ∧ ccut < 4/M ∧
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
          ∃ Φ : ℕ → ℝ → ℝ, (∀ k ≤ N, OriginalReceiverStoppedCharts.QuietLift q L k
            (QuietHierarchyInitialCarrier.tag eQ p) (Φ k)) ∧
          ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ),
          TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rtop Ctop Gtop K N p uOut
            (hq₁ := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e ∧
          LowerMatchingData q L B N p uOut (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ e ∧
          ∀ ψ : ℝ,
            let Ω := (e ψ).vorticity
            let μ := TriggeredHierarchyFiniteTagDataC1.tag
              (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ
            let μQ := QuietHierarchyInitialCarrier.tag eQ p
            let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ
            ChosenScaleDeepPrefix.Prefix q L K δ N μ Ω ∧
            (∀ k : ℕ, N=k+1 → CoveredUpperGradientMaterialMeans.InitialExpansion q L δ rn ap Rp Cp Cg K C₀ k Ω μ
              (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ ∧
                (∃ Tg > 0, Tg ≤ 1 ∧ OriginalReceiverSignedPrefix.Interval q L δ rn ap CQ Csched sEnt M ccut Uboot N k Ω μ μQ μ₀ (Φ k) ψ 0 (Tg/tau q L k)) ∧ ∀ T > 0, T ≤ 1 →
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
                    (∀ v ∈ Icc (0:ℝ) S, Expansion q L E' K Cpair Cliteral Cgeometry (impulseCoefficient Cgeometry K)
                      (costCoefficient Cgeometry K) C₀ te N k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut θ v) ∧
                    (te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
                     OriginalReceiverSignedPrefix.Interval q L δ rn ap CQ Csched sEnt M ccut Uboot N k Ω μ μQ μ₀ (Φ k) θ te (timeRatio q L k*S))) := by
  obtain ⟨sEnt,hEnt,M,hM,ccut,hCut,hMc,hc4,budget,hBudget,hActual⟩ :=
    OriginalReceiverSignedPrefix.on_original_histories
  obtain ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,hOrbit⟩ :=
    WeightedUpperGradientSmall.exists_family hCs lambda_pos hq hCfr hQuietCap0 hc hcmax ε hε hδ hδmax
      hrn hap hapmax hrnmax degrees Lbase Kbase
  refine ⟨sEnt,hEnt,M,hM,ccut,hCut,hMc,hc4,B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,?_⟩
  intro K hK
  obtain ⟨Cg,hCg,a,ha,u,C₀,hC₀,hSource,hRest⟩ := hOrbit K hK
  refine ⟨Cg,hCg,a,ha,u,C₀,hC₀,hSource,?_⟩
  intro hStar Cinit hStar0 hStar1 hCinit
  obtain ⟨εref,hεref,uRef,hRef,Ta,hTa,hR,Tplus,hPlus,b,hb,hbTa,hTb,qSect,hMatch,hOrbitEq,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCg4,CArc,hCArc,Ctime,hCt,Cstate,hCst,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGt,Rpair,hRpair,hRpr,hRpa,Cpair,hCpair,Cgrowth,hGrow,Cliteral,hClit,hChoose⟩ :=
    hRest hStar0 hStar1 hCinit
  refine ⟨εref,hεref,uRef,hRef,Ta,hTa,hR,Tplus,hPlus,b,hb,hbTa,hTb,qSect,hMatch,hOrbitEq,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCg4,CArc,hCArc,Ctime,hCt,Cstate,hCst,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGt,Rpair,hRpair,hRpr,hRpa,Cpair,hCpair,Cgrowth,hGrow,Cliteral,hClit,?_⟩
  intro target hTarget
  obtain ⟨threshold,hThreshold,hLarge⟩ := hChoose budget hBudget target hTarget
  have hRn : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  obtain ⟨Lmin,hAfter⟩ := eventually_atTop.mp (hActual u hq ha ((le_max_left _ _).trans (hK₀.trans hK))
    hC₀ hSource B CQ δ rn ap Uboot Csched hCQ hδ hδmax hrn hRn hap hBoot hCs)
  refine ⟨threshold,hThreshold,?_⟩
  intro request
  obtain ⟨L,hL,hMargins,hNum,hFamilies⟩ := hLarge (max request Lmin)
  have hLate : Lmin ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  refine ⟨L,(max_le_max_left _ (le_max_left _ _)).trans hL,hMargins,hNum,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,hQuiet,e,hTop,hLower,hHistory⟩ := hFamilies N
  obtain ⟨φ,hφ,hSigned⟩ := hAfter L hLate hQ
  let Φ := fun k : ℕ => φ ⟨min k N,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hΦ (k : ℕ) (hk : k ≤ N) : OriginalReceiverStoppedCharts.QuietLift q L k
      (QuietHierarchyInitialCarrier.tag eQ p) (Φ k) := by
    simpa only [Φ,min_eq_left hk] using hφ ⟨min k N,Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨eQ,p,hQ,hQuiet,Φ,hΦ,e,hTop,hLower,?_⟩
  intro ψ
  obtain ⟨hPrefix,hInit,hMeasured⟩ := hHistory ψ
  have hSig (k : ℕ) (hk : k < N) := hSigned e hTop.2.1 hLower ψ ⟨k,Nat.lt_succ_of_lt hk⟩ hk
  refine ⟨hPrefix,?_,?_⟩
  · intro k hk
    obtain ⟨hExpansion,⟨T,hT,hT1,hOp⟩,hZero⟩ := hInit k hk
    have hkN : k < N := by omega
    refine ⟨hExpansion,⟨T,hT,hT1,?_⟩,hZero⟩
    simpa only [Φ,min_eq_left hkN.le] using hSig k hkN 0 (T/tau q L k) ψ hOp
  · intro k hk T ta hT hT1 hta
    dsimp only
    intro hArcEnd hMacro radius hRadius hSep hCore hBox hEnergy hM24 hSupp A U V θ ξ hAUV hξ hCfg hClose
    obtain ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget',hInherit,hOut⟩ :=
      hMeasured k hk T ta hT hT1 hta hArcEnd hMacro radius hRadius hSep hCore hBox hEnergy hM24 hSupp
        A U V θ ξ hAUV hξ hCfg hClose
    refine ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget',hInherit,?_⟩
    intro S hS hEnd
    obtain ⟨hStage,hLiteral⟩ := hOut S hS hEnd
    refine ⟨hStage,?_⟩
    intro angle hAngle
    obtain ⟨hζ,hPrice,hPhys,hCovered⟩ := hLiteral angle hAngle
    refine ⟨hζ,hPrice,hPhys,?_⟩
    intro hCover
    obtain ⟨hE,hOp⟩ := hCovered hCover
    refine ⟨hE,?_⟩
    intro hSchedule
    have hkN : k < N := hk
    simpa only [Φ,min_eq_left hkN.le] using hSig k hkN _ _ angle (hOp hSchedule)

end EulerLean.Patch.PreparedReceiverSignedProjection
