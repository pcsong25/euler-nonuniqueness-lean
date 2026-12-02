import EulerLean.Patch.UpperGradientMaterialMeans
import EulerLean.Patch.ActivatedDeepGradientTailsC1
import EulerLean.Patch.TopPhysicalUpperStart

/-! The material-mean expansion on the current common physical interval.
Each strictly finer donor is observed on its own original outgoing section.
At the first receiver this coverage follows from the finite index range. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CoveredUpperGradientMaterialMeans
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 PhysicalNeutralGradientTails MatchedOutgoingPhysicalGradient
open MatchedOutgoingNeutralEnvelopes ActivatedDeepGradientTails UpperGradientMaterialMeans
open HierarchyQuietSelectedTriggeredInitializationC1 MatchedTriggeredOutgoingImpulse
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- The full physical strain at the true means on the entire current
closed stage. The deep jet follows from the actual outgoing packets at the
same physical time and the quiet jet from the unit-time quiet history. -/
theorem on_interval {q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg K E a C₀ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (hk : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*h L^beta q < δ)
    (hta : 0 ≤ ta) (hsout : 0 ≤ sout) (hS : 0 < S)
    (hEnd : time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T)
    (hK : 16 ≤ K) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hE : (eta q L (k+1))^2 ≤ E) (hE1 : E ≤ 1)
    (p : Parameters q L B N) (u : ℝ → VortexState) (ha : a < 0)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ θ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (hQuiet : ∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t N k μQ) :
    let n := k+1
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Ω := (e ψ).vorticity
    let τ := tau q L n
    let te := time ta τ sout
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μ u ta sout S E (Circle.exp θ) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y = 0) →
    ActivatedCoverage q L δ Ctail K te (te+τ*S) N k Ω μ →
    ∀ v ∈ Icc (0:ℝ) S, Expansion q L E K Cp Cg Cgeometry (impulseCoefficient Ctail K)
      (costCoefficient Ctail K) C₀ te N k μ μQ u θ v := by
  dsimp only
  intro hStage hMacro hCover
  let τ := tau q L (k+1)
  let te := time ta τ sout
  let stop := te+τ*S
  have hτ := tau_pos q L (k+1)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτ.le hsout)
  have hStop : te ≤ stop := le_add_of_nonneg_right (mul_nonneg hτ.le hS.le)
  obtain ⟨hFlow,hTr,h1,hTop,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hFlow hTr h1 hTop
  have hSub (t : ℝ) (ht : t ∈ Icc te stop) : t ∈ Icc (0:ℝ) T := ⟨hte.trans ht.1,ht.2.trans hEnd⟩
  obtain ⟨hCI,hCB,_,hDeep⟩ := ActivatedDeepGradientTails.on_interval hq hL hδ.le hδmax hK hte hStop
    (hEnd.trans hT1) ((Nat.le_succ _).trans hk) p (u 0) he ψ hCover (by
      intro t ht j hj i
      rw [←hRef t (hSub t ht)]
      exact hMacro t (hSub t ht) j hj i)
  intro v hv
  let t := time te τ v
  have ht : t ∈ Icc te stop := ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hv.1),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)⟩
  exact UpperGradientMaterialMeans.on_stage hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd
    ((by norm_num : (0:ℝ) ≤ 16).trans hK) hCp hCg hE hE1 hCI hCB p u ha hSource he ψ θ μQ
    hStage hMacro v hv (hDeep t ht).2.2.2 (hQuiet t ⟨(hSub t ht).1,(hSub t ht).2.trans hT1⟩)

/-- One positive stage from physical time zero, with the prepared top's
zero section allowance beyond its core variance and its original angle. -/
def InitialExpansion (q L δ rn ap Rp Cp Cg K C₀ : ℝ) (k : ℕ) (Ω : ℝ → Plane → ℝ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (ψ : ℝ) : Prop :=
  let n := k+1
  let E := (eta q L n)^2
  let τ := tau q L n
  ∃ T > 0, T ≤ 1 ∧ Cg*(E+HierarchyRemoteClockCapsC1.clockCap q L n*(T/τ)) ≤ 1/8 ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ n, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y=0) ∧
    PhysicalStageEstimate T q L δ 0 4 rn ap Rp Cp Cg K n k Ω μ u 0 0 (T/τ) E (Circle.exp ψ) ∧
    ∀ v ∈ Icc (0:ℝ) (T/τ), Expansion q L E K Cp Cg 4 (impulseCoefficient 4 K) (costCoefficient 4 K)
      C₀ 0 n k μ μQ u ψ v

/-- The common-interval assumption has no members strictly above the
adjacent donor at this cutoff, including both endpoints. -/
theorem at_top {q L B δ rn ap Rp Cp Cg K a C₀ : ℝ} {k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*h L^beta q < δ)
    (hK : 16 ≤ K) (hCp : 1 ≤ Cp) (hCg : 1 ≤ Cg) (ha : a < 0) (p : Parameters q L B (k+1)) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (hQuiet : ∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t (k+1) k μQ) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    TopPhysicalUpperStart.Comparison q L δ rn ap Rp Cp Cg K k Ω μ μQ u ψ →
      InitialExpansion q L δ rn ap Rp Cp Cg K C₀ k Ω μ μQ u ψ := by
  dsimp only
  rintro ⟨T,hT,hT1,hBudget,hMacro,hStage,_⟩
  refine ⟨T,hT,hT1,hBudget,hMacro,hStage,?_⟩
  let τ := tau q L (k+1)
  have hτ : 0 < τ := tau_pos q L (k+1)
  have he₀ := (L_pos_of_log_eight_le hL).le
  have hη := (SourceEtaSmall.eta_le_etaStar hq he₀ (k+1)).trans (etaStar_le_one hq he₀)
  have hη2 : (eta q L (k+1))^2 ≤ 1 := (pow_le_pow_left₀ (eta_pos q L _).le hη 2).trans_eq (one_pow 2)
  have hEnd : time 0 τ 0+τ*(T/τ) ≤ T := by
    simp only [time,mul_zero,add_zero,zero_add]
    exact (by field_simp : τ*(T/τ)=T).le
  have hCover : ActivatedCoverage q L δ 4 K (time 0 τ 0) (time 0 τ 0+τ*(T/τ)) (k+1) k
      (e ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) := by
    intro j hj
    simp only [Finset.Ico_self,Finset.notMem_empty] at hj
  have hh := on_interval le_rfl hT hT1 hq hL hScale hδ hδmax hSmall le_rfl le_rfl (div_pos hT hτ) hEnd
    hK (zero_le_one.trans hCp) (zero_le_one.trans hCg) le_rfl hη2 p u ha hSource he ψ ψ μQ hQuiet hStage hMacro hCover
  simpa only [time,mul_zero,add_zero] using hh

/-- One scale chosen before all cutoffs serves the actual matched finite
Euler families. The top expansion starts from zero for every original
rotation. Later measured sections retain their original fixed rotation and
supply the expansion throughout any common interval covered by all their
strictly deeper outgoing donors. -/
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
            (∀ k : ℕ, N=k+1 → InitialExpansion q L δ rn ap Rp Cp Cg K C₀ k Ω μ
              (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ) ∧
            MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              ap threshold (min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)) uRef qSection N Ω μ
              fun k T ta sout S E rot =>
                PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrowth K N k Ω μ uOut ta sout S E rot ∧
                ∀ θ : ℝ, rot=Circle.exp θ →
                  let τ := tau q L (k+1)
                  let te := time ta τ sout
                  ActivatedCoverage q L δ Cgeometry K te (te+τ*S) N k Ω μ →
                  ∀ v ∈ Icc (0:ℝ) S, Expansion q L E K Cpair Cgrowth Cgeometry (impulseCoefficient Cgeometry K)
                    (costCoefficient Cgeometry K) C₀ te N k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut θ v := by
  obtain ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,hOuter⟩ := TopPhysicalUpperStart.exists_family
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
  refine ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,?_⟩
  intro target htarget
  obtain ⟨threshold,hTh,hLate⟩ := hTarget target htarget
  refine ⟨threshold,hTh,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hMargins,hNum,hFamily⟩ := hLate Lrequest
  refine ⟨L,hL,hMargins,hNum,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,hHistory⟩ := hFamily N
  refine ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,?_⟩
  intro ψ
  obtain ⟨hPrefix,hTop,hMeasured⟩ := hHistory ψ
  refine ⟨hPrefix,?_,?_⟩
  · intro k hk
    subst N
    exact at_top hq hNum.1 hNum.2.1 hδ hδmax hNum.2.2.1 hK16 hCp hCg ha p u hSource hPrimitive.2.1 ψ _
      (hQuiet k (Nat.le_succ _)) (hTop k rfl)
  · intro k hk T ta hT hT1 hta
    dsimp only
    intro hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V φ ξ hBox hξ hConfig hClose
    obtain ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget,hInherit,hOut⟩ :=
      hMeasured k hk T ta hT hT1 hta hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport
        A U V φ ξ hBox hξ hConfig hClose
    refine ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget,hInherit,?_⟩
    intro S hS hEnd
    have hStage := hOut S hS hEnd
    refine ⟨hStage,?_⟩
    intro θ hθ hCover
    have hE1 := hTarget.trans ((min_le_right _ _).trans (OutgoingPairGrowthGuardSmall.exists_threshold hq hGrow 0).2.1)
    exact on_interval hk hT hT1 hq hNum.1 hNum.2.1 hδ hδmax hNum.2.2.1 hta
      ((sub_pos.mpr hbTa).trans hBand.1).le hS hEnd hK16 (zero_le_one.trans hCpair) (zero_le_one.trans hGrow)
      (le_max_left _ _) hE1 p u ha hSource hPrimitive.2.1 ψ θ _ (hQuiet k ((Nat.le_succ k).trans hk))
      (by simpa only [hθ] using hStage) hMacro hCover

end EulerLean.Patch.CoveredUpperGradientMaterialMeans
