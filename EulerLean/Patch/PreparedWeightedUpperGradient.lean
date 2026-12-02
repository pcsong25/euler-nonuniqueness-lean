import EulerLean.Patch.MaterialUpperGradientIntegral
import EulerLean.Patch.TriggeredHierarchyLowerPatchGapPrefixC1
import EulerLean.Patch.TriggeredHierarchyTopOutgoingGapsC1

/-! Realization of the weighted upper-gradient estimate on the first
receiver. The original cutoff family supplies a positive common interval
before its first measured crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PreparedWeightedUpperGradient
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedTriggeredInitializationC1
open MatchedTriggeredOutgoingImpulse MatchedOutgoingPhysicalGradient UpperGradientMaterialMeans
open MatchedOutgoingNeutralEnvelopes ActivatedDeepGradientTails PhysicalNeutralGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

private theorem numerical {q ap δ : ℝ} (hq : 3 ≤ q) (hap : 0 < ap) (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, h L/4 ≤ δ ∧ (∀ j : ℕ, B*ReferenceBox.width q L j < 1/16) ∧
      ∀ j : ℕ, eta q L j < ap/64 := by
  have hh : Tendsto h atTop (𝓝 (0:ℝ)) := Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < 4*δ by positivity)),
    ReferenceBox.eventually_all_small (B:=|B|) hq (abs_nonneg B) (by norm_num : (0:ℝ) < 1/16),
    SourceEtaSmall.eventually_all_small hq (show 0 < ap/64 by positivity)] with L hMargin hBox hEta
  refine ⟨by linarith only [hMargin],?_,fun j => (hEta.2 j).2.1⟩
  intro j
  have hw : 0 ≤ ReferenceBox.width q L j :=
    add_nonneg (mul_nonneg (tau_pos q L j).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self B) hw).trans_lt (hBox.2 j)

/-- The actual lower charts give the lower gaps and core radii, while
the orbit supplies the top separated-pair gaps at the original angle. -/
theorem initial_geometry {q L B ap K a₀ C₀ : ℝ} {N : ℕ} {hq₀ : 1 < q} (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hK : 16 ≤ K) (hBox : ∀ j : ℕ, B*ReferenceBox.width q L j < 1/16) (hEta : ∀ j : ℕ, eta q L j < ap/64)
    (p : Parameters q L B N) (u : ℝ → VortexState) (ha : a₀ < 0)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    ∃ T > 0, T ≤ 1 ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N,
      (∀ i l : Fin 4, i ≠ l → ap*d q L j ≤ ‖center (μ j i t)-center (μ j l t)‖) ∧
      ∀ i, ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (center (μ j i t)) (ap*d q L j/32) → μ j i t y=0 := by
  dsimp only
  let ρ := ap/64
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρmax : ρ ≤ 1/64 := by dsimp only [ρ]; linarith only [hapmax]
  have hSmall (j : Fin (N+1)) (_ : (j:ℕ) < N) : eta q L j < ρ := hEta j
  obtain ⟨Tl,hTl,_,hLow⟩ := TriggeredHierarchyLowerPatchGapPrefixC1.exists_prefix hρ hρmax (C:=1) le_rfl hBox hSmall p (u 0) he ψ
  obtain ⟨Tr,hTr,_,hLowCore⟩ := TriggeredHierarchyInitialNonUPrefixC1.exists_prefix hρ (C:=1) le_rfl hBox hSmall p (u 0) he ψ
  obtain ⟨hOrbit,hA,hV,hU,hC,hR,_⟩ := hSource
  obtain ⟨Tn,hTn,hTn1,_,_,_,hAt,hGap⟩ := TriggeredHierarchyTopOutgoingGapsC1.exists_prefix
    ha hK hap (hapmax.trans_lt (by norm_num)) (C:=1) le_rfl (hEta N) hapmax le_rfl u
    (fun s hs => (hOrbit s hs).2) (fun s hs => (hOrbit s hs).1) hA hV hU hC hR p he ψ
  let T := min Tn (min Tl Tr)
  refine ⟨T,lt_min hTn (lt_min hTl hTr),(min_le_left _ _).trans hTn1,?_⟩
  intro t ht j hj
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  have hd := d_pos q L j
  have hrad : ρ*d q L j ≤ ap*d q L j/32 := by dsimp only [ρ]; nlinarith only [mul_nonneg hap.le hd.le]
  by_cases hjN : j=N
  · subst j
    have htn : t ∈ Icc (0:ℝ) Tn := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
    refine ⟨(hGap t htn).1,?_⟩
    intro i
    have hi := (hAt t htn).2.2.2.2.2.2.2 i
    filter_upwards [hi] with y hy hout
    exact hy (fun hin => hout (Metric.closedBall_subset_closedBall hrad
      (by simpa only [mul_comm] using Metric.ball_subset_closedBall hin)))
  · have hjlt := lt_of_le_of_ne hj hjN
    let idx : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have htl : t ∈ Icc (0:ℝ) Tl := ⟨ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have htr : t ∈ Icc (0:ℝ) Tr := ⟨ht.1,ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    refine ⟨fun i l hil => ?_,fun i => ?_⟩
    · exact ((mul_le_mul_of_nonneg_right hapmax hd.le).trans_eq (by ring)).trans ((hLow t htl idx hjlt).2.1 i l hil)
    · have hi := (hLowCore t htr idx hjlt).2.2.2.2 i
      exact hi.mono (fun y hy hout => hy fun hin =>
        hout (Metric.closedBall_subset_closedBall hrad (Metric.ball_subset_closedBall hin)))

/-- The actual weight and derivative on a positive physical-zero section
of the prepared first receiver. Here the original section error is zero. -/
def InitialIntegral (q L ap Cp Cg K C₀ Wg Wm lam : ℝ) (k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (ψ : ℝ) : Prop :=
  let E := (eta q L (k+1))^2
  let C := UpperGradientMaterialMeans.gradientCoefficient K Cp Cg 4 (impulseCoefficient 4 K) (costCoefficient 4 K) C₀
  let Cline := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  ∃ Tg > 0, Tg ≤ 1 ∧ ∀ U ∈ Icc (0:ℝ) (Tg/tau q L k), ∀ b : ℝ → ℝ,
    IntegrableOn b (Icc 0 U) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ b s) →
    WeightedPhysicalGradientTails.Weighted b (MaterialUpperGradientIntegral.fixedError q L 0 (k+1) k μ μQ u ψ) U
      (Wg* |C| *WeightedUpperGradientEnvelope.cost q L E k+
       Wm*Cline*(C₀+4)*(tau q L k*h L^beta q+(D q L k)⁻¹))

/-- The fixed section error and the error integrated from the very same
section on the actual quiet and triggered receiver paths. -/
def StageIntegral (q L E K Cp Cg Cgeometry C₀ ap te S Wg Wm lam : ℝ) (N k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ : ℝ) : Prop :=
  let s₀ := te/tau q L k
  let C := gradientCoefficient K Cp Cg Cgeometry (impulseCoefficient Cgeometry K) (costCoefficient Cgeometry K) C₀
  let Cline := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  ∀ U ∈ Icc (0:ℝ) (timeRatio q L k*S), ∀ b : ℝ → ℝ,
    IntegrableOn b (Icc 0 U) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ b s) →
    WeightedPhysicalGradientTails.Weighted b (MaterialUpperGradientIntegral.fixedError q L te N k μ μQ u θ) U
      (Wg* |C| *(1+s₀)^6*WeightedUpperGradientEnvelope.cost q L E k+
       Wm*Cline*(C₀+4)*(1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹))

/-- One scale before all cutoffs supplies the positive initial physical
interval and the signed weighted gradient on every covered measured
section of these same histories. -/
theorem exists_family {lam : ℝ} (hlam : 0 < lam) {q Cfr hQuietCap c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hQuietCap0:0≤hQuietCap)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees : Finset ℕ) (Lbase Kbase : ℝ) :
    ∃ Wg > 0, ∃ Wm > 0, ∃ B : ℝ, ∃ CQ ≥ 1, ∃ Rp > 0, Rp < 3*rn/4 ∧ Rp ≤ ap/64 ∧ ∃ Cp ≥ 1,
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
              (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ ∧
                InitialIntegral q L ap Cp Cg K C₀ Wg Wm lam k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ ∧ ∀ T > 0, T ≤ 1 →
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
                    StageIntegral q L E' K Cpair Cliteral Cgeometry C₀ ap te S Wg Wm lam N k μ
                      (QuietHierarchyInitialCarrier.tag eQ p) uOut θ) := by

  obtain ⟨Wg,hWg,Wm,hWm,hWeight⟩ := MaterialUpperGradientIntegral.on_stage hlam
  obtain ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,hOuter⟩ := LiteralUpperGradientMaterialMeans.exists_family
    hq hCfr hQuietCap0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase Kbase
  refine ⟨Wg,hWg,Wm,hWm,B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,?_⟩
  intro K hK
  have hK16 : 16 ≤ K := (le_max_left _ _).trans (hK₀.trans hK)
  obtain ⟨Cg,hCg,a₀,ha,u,C₀,hC₀,hSource,hSections⟩ := hOuter K hK
  refine ⟨Cg,hCg,a₀,ha,u,C₀,hC₀,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,Clit,hLit,hTarget⟩ :=
    hSections hStar0 hStar16 hCi
  refine ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,Clit,hLit,?_⟩
  intro target htarget
  obtain ⟨threshold,hTh,hChoose⟩ := hTarget (min target 1) (lt_min htarget zero_lt_one)
  obtain ⟨Lmin,hAfter⟩ := eventually_atTop.mp (numerical hq hap hδ B)
  refine ⟨threshold,hTh,?_⟩
  intro request
  obtain ⟨L,hL,hMargins,hNum,hFamily⟩ := hChoose (max request Lmin)
  obtain ⟨hMargin,hBox,hEta⟩ := hAfter L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  refine ⟨L,(max_le_max_left Lbase (le_max_left _ _)).trans hL,hMargins,hNum,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,hHistory⟩ := hFamily N
  refine ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,?_⟩
  intro ψ
  obtain ⟨hPrefix,hInitial,hMeasured⟩ := hHistory ψ
  refine ⟨hPrefix,?_,?_⟩
  · intro k hk
    subst N
    obtain ⟨hInit,hZero⟩ := hInitial k rfl
    refine ⟨hInit,?_,hZero⟩
    obtain ⟨T,hT,hT1,_,hMacro,hStage,_⟩ := hInit
    obtain ⟨Tg,hTg,_,hGeom⟩ := initial_geometry hap hapmax hK16 hBox hEta p u ha hSource hPrimitive.2.1 ψ
    let Tg' := min T Tg
    have hTg' : 0 < Tg' := lt_min hT hTg
    have hGT : Tg' ≤ T := min_le_left _ _
    let τ := tau q L k
    let τD := tau q L (k+1)
    let r := timeRatio q L k
    have hτ : 0 < τ := tau_pos q L k
    have hτD : 0 < τD := tau_pos q L (k+1)
    have hEnd : time 0 τD 0+τD*(T/τD) ≤ T := by
      simp only [time,mul_zero,add_zero,zero_add]
      exact (mul_div_cancel₀ _ hτD.ne').le
    have hη1 : (eta q L (k+1))^2 ≤ 1 := by
      have hη : eta q L (k+1) ≤ 1 := (hEta (k+1)).le.trans (by linarith only [hapmax])
      simpa only [one_pow] using pow_le_pow_left₀ (eta_pos q L _).le hη 2
    have hGeo {t : ℝ} (ht : t ∈ Icc (0:ℝ) Tg') := hGeom t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
    have hEmpty : ActivatedCoverage q L δ 4 K (time 0 τD 0) (time 0 τD 0+τD*(T/τD)) (k+1) k (e ψ).vorticity
        (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) := by
      intro j hj
      simp only [Finset.Ico_self,Finset.notMem_empty] at hj
    refine ⟨Tg',hTg',hGT.trans hT1,?_⟩
    intro U hU bRate hbRate hlower
    have htU : τ*U ≤ Tg' := (mul_comm τ U).trans_le ((le_div_iff₀ hτ).mp hU.2)
    have hClock : r*(T/τD)=T/τ := by dsimp only [r,timeRatio,τ,τD]; field_simp [(tau_pos q L _).ne']
    have hrU : U ≤ r*(T/τD) := by rw [hClock]; exact (le_div_iff₀ hτ).mpr ((mul_comm U τ).trans_le (htU.trans hGT))
    have ww := hWeight (Ctail:=4) (k:=k) le_rfl hT hT1 hq hNum.1 hNum.2.1 hδ hδmax hNum.2.2.1 hap hMargin
      (ta:=0) (sout:=0) le_rfl le_rfl (div_pos hT hτD) hEnd hK16 (zero_le_one.trans hCp) (zero_le_one.trans hCg)
      le_rfl hη1 p u ha hC₀.le hSource hQ hPrimitive.2.1 ψ ψ hStage hMacro Tg' hTg' hGT (fun _ => ap)
      (fun _ _ => ⟨le_rfl,hapmax.trans (by norm_num)⟩)
      (fun _ ht j hj => (hGeo ht j hj.2).1) (fun _ ht j hj => (hGeo ht j hj.2).2)
      hEmpty (hQuiet k (Nat.le_succ k)) U hU.1 hrU (by simpa only [time,mul_zero,add_zero,zero_add] using htU) bRate hbRate hlower
    simpa only [time,mul_zero,add_zero,zero_div,one_pow,mul_one] using ww
  · intro k hk T ta hT hT1 hta
    dsimp only
    intro hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V φ ξ hBox0 hξ hConfig hClose
    obtain ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget0,hInherit,hOut⟩ :=
      hMeasured k hk T ta hT hT1 hta hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport
        A U V φ ξ hBox0 hξ hConfig hClose
    refine ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,
      hTarget0.trans (min_le_min_right _ (min_le_left _ _)),hInherit,?_⟩
    intro S hS hEnd
    obtain ⟨hOld,hLiteral⟩ := hOut S hS hEnd
    refine ⟨hOld,?_⟩
    intro θ hθ
    obtain ⟨hζ,hPay,hPhys,hCovered⟩ := hLiteral θ hθ
    refine ⟨hζ,hPay.trans (min_le_left _ _),hPhys,?_⟩
    intro hCover
    refine ⟨hCovered hCover,?_⟩
    intro U hU bRate hbRate hlower
    have hsd := ((sub_pos.mpr hbTa).trans hBand.1).le
    have hτ := tau_pos q L k
    have hClock : tau q L k*(timeRatio q L k*S)=tau q L (k+1)*S := by
      rw [←mul_assoc]; congr 1; exact mul_div_cancel₀ _ hτ.ne'
    have htU := add_le_add (le_refl (time ta (tau q L (k+1)) sout)) (mul_le_mul_of_nonneg_left hU.2 hτ.le)
    rw [hClock] at htU
    exact hWeight hk hT hT1 hq hNum.1 hNum.2.1 hδ hδmax hNum.2.2.1 hap hMargin hta hsd hS hEnd
      hK16 (zero_le_one.trans hCpair) (zero_le_one.trans hLit) (le_add_of_nonneg_left hζ) (hPay.trans (min_le_right _ _))
      p u ha hC₀.le hSource hQ hPrimitive.2.1 ψ θ hPhys hMacro T hT le_rfl radius
      (fun j hj => hRadius j (hj.2.trans hk)) (fun t ht j hj => hSep t ht j (hj.2.trans hk))
      (fun t ht j hj => hCore t ht j (hj.2.trans hk)) hCover (hQuiet k ((Nat.le_succ _).trans hk))
      U hU.1 hU.2 (htU.trans hEnd) bRate hbRate hlower

end EulerLean.Patch.PreparedWeightedUpperGradient
