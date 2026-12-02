import EulerLean.Patch.MatchedOutgoingPhysicalGradient
import EulerLean.Patch.ChosenScaleDeepPrefix

/-! Printed pp. 39–45, 60–61, 68–69. Make the quiet selection at a
scale where every originally prescribed triggered angle has the measured
section construction and the initial deeper-tail estimate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MatchedQuietTriggeredPhysicalFamily
open Set MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic
open QuietHierarchyEulerParameterFamily (Parameters)
open HierarchyQuietSelectedTriggeredInitializationC1 PhysicalNeutralGradientTails
open MatchedTriggeredOutgoingImpulse MatchedOutgoingPhysicalGradient
open scoped ENNReal Topology

private theorem match_lower {q L B δ rn ap Rpair Cp Cs K CQ : ℝ} {N : ℕ} {hq₁ : 1 < q}
    (pq : Parameters q L B N) (u : ℝ → VortexState)
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B pq (u 0) ψ)}
    (hQ : QuietData q L B δ rn CQ N eQ pq)
    (hT : TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rpair Cp Cs K N pq u eT) :
    LowerMatchingData q L B N pq u eQ eT := by
  have hQTag := hQ.2.1
  intro ψ n hn i
  have hInitial:=TriggeredHierarchyInitialData.lower_initial_eq pq (u 0) ψ n hn i
  have hQ0:=((hQTag pq).2.2.2.2 (n,i)).2.1
  have hT0:=hT.2.2.2.2.2.2.1 ψ n hn i
  have hCurrent:TriggeredHierarchyFiniteTagDataC1.tag pq (u 0) eT ψ n i 0=
      QuietHierarchyInitialCarrier.tag eQ pq n i 0:=by
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,QuietHierarchyInitialCarrier.tag,
      dif_pos hn.le,Fin.eta,QuietHierarchyEulerParameterFamily.radii] using hT0.trans hQ0.symm
  have hRows:=TriggeredHierarchyInitialData.disk_moments pq (u 0) ψ (n,i)
  rw [hInitial.2] at hRows
  have hTIntegral:Integrable (fun x:Plane=>TriggeredHierarchyFiniteTagDataC1.tag pq (u 0) eT ψ n i 0 x •x) volume:=by
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn.le,Fin.eta,hT0] using hRows.1
  have hQIntegral:Integrable (fun x:Plane=>QuietHierarchyInitialCarrier.tag eQ pq n i 0 x •x) volume:=by
    rw [←hCurrent]
    exact hTIntegral
  refine ⟨hInitial.1,?_,hCurrent,hTIntegral,hQIntegral,?_,?_⟩
  · simpa only [TriggeredHierarchyFiniteTagDataC1.initialTag,QuietHierarchyInitialCarrier.initialTag,
      dif_pos hn.le,Fin.eta,QuietHierarchyEulerParameterFamily.radii] using hInitial.2
  · change (∫x:Plane,TriggeredHierarchyFiniteTagDataC1.tag pq (u 0) eT ψ n i 0 x •x)=_
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn.le,Fin.eta,hT0,hInitial.1] using hRows.2
  · rw [←hCurrent]
    change (∫x:Plane,TriggeredHierarchyFiniteTagDataC1.tag pq (u 0) eT ψ n i 0 x •x)=_
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn.le,Fin.eta,hT0,hInitial.1] using hRows.2

/-- One scale, one outgoing orbit, and the quiet lower disks at every cutoff. -/
theorem exists_family {q Cfr hQuietCap c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hQuietCap0:0≤hQuietCap)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees : Finset ℕ) (Lbase Kbase : ℝ) :
    ∃ B : ℝ, ∃ CQ ≥ 1, ∃ K₀ ≥ max 16 Kbase, ∀ K ≥ K₀, ∃ a < 0, ∃ uOut : ℝ → VortexState, ∃ C₀ > 0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ uOut ∧
      ∀ {hStar Cinit : ℝ}, 0 < hStar → hStar < 1/16 → 1 ≤ Cinit →
      ∃ ε > 0, ∃ uRef : ℝ → VortexState, FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
      ∃ Ta > 0, Intrinsic.R (uRef Ta).1 (uRef Ta).2 = 8*K^2 ∧
      ∃ Tplus > Ta, ∃ b > 0, b < Ta ∧ Ta+b < Tplus ∧ ∃ qSection : Circle,
        RotationNormalization.rotateState qSection (uOut 0) = uRef Ta ∧
        (∀ s ∈ Ioi (max a ((-ε)-Ta)), uRef (Ta+s) = RotationNormalization.rotateState qSection (uOut s)) ∧
      ∃ δarc > 0, ∃ cstar > 0, ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1, ∃ Ctime > 0, ∃ Cstate > 0,
      ∃ Rtop > 0, ∃ Ctop ≥ 1, ∃ Gtop ≥ 1, ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ ap/64 ∧ ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1,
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
            MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              ap threshold (min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)) uRef qSection N Ω μ
              fun k T ta sout S E rot =>
                PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrowth K N k Ω μ uOut ta sout S E rot := by
  obtain ⟨B,CQ,hCQ,_,_,_,_,_,_,_,_,hQchoose⟩ :=
    PhysicalNeutralGradientTails.quiet_family hq hCfr hQuietCap0 hc hcmax ε hε hδ hδmax
      hrn hap hapmax hrnmax degrees Lbase
  obtain ⟨Kd,hKd,hDeep⟩ := ChosenScaleDeepPrefix.exists_threshold hq hrn hap hapmax hrnmax
    hδ hδmax B Kbase
  obtain ⟨K₀,hK₀,hStage⟩ := MatchedOutgoingPhysicalGradient.exists_family hq hrn hap hapmax hrnmax
    hδ hδmax B Kd
  have hd₀ : Kd ≤ K₀ := (le_max_right _ _).trans hK₀
  refine ⟨B,CQ,hCQ,K₀,hKd.trans hd₀,?_⟩
  intro K hK
  obtain ⟨a,ha,u,C₀,hC₀,hSource,hOut⟩ := hStage K hK
  refine ⟨a,ha,u,C₀,hC₀,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,hRrn,hRap,Cpair,hCp,Cgrow,hCg,hTarget⟩ :=
    hOut hStar0 hStar16 hCi
  refine ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRp,hRrn,hRap,Cpair,hCp,Cgrow,hCg,?_⟩
  intro target htarget
  obtain ⟨threshold,hth,hLate⟩ := hTarget target htarget
  refine ⟨threshold,hth,?_⟩
  intro Lrequest
  obtain ⟨Lstage,hStageBase,_,hAt⟩ := hLate (max Lbase Lrequest)
  obtain ⟨Ld,hLd,hPrefix⟩ := hDeep K (hd₀.trans hK) a ha u C₀ hSource Lstage
  obtain ⟨L,hL,_,hQuiet⟩ := hQchoose Ld
  have hdL : Ld ≤ L := (le_max_right _ _).trans hL
  have hsL : Lstage ≤ L := hLd.trans hdL
  obtain ⟨hMargins,hNumeric,hFamilies⟩ := hAt L hsL
  refine ⟨L,hStageBase.trans hsL,hMargins,hNumeric,?_⟩
  intro N
  obtain ⟨eQ,pq,hQ,_,_,_,hQuietJets⟩ := hQuiet N
  obtain ⟨e,hTop,hMeasured⟩ := hFamilies N pq
  refine ⟨eQ,pq,hQ,hQuietJets,e,hTop,match_lower pq u hQ hTop,?_⟩
  intro ψ
  exact ⟨hPrefix L hdL pq hTop.2.1 ψ,hMeasured ψ⟩

end EulerLean.Patch.MatchedQuietTriggeredPhysicalFamily
