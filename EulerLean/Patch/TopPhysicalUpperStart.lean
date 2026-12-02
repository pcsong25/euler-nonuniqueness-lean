import EulerLean.Patch.TopOutgoingInitialStage
import EulerLean.Patch.MatchedQuietTriggeredPhysicalFamily
import EulerLean.Patch.PhysicalTriggeredQuietUpperDifferenceC1

/-! The actual first receiver under the prescribed finest outgoing cluster.
The upper sum ends at the adjacent donor. Its signed quadrupole and the
quiet derivative are evaluated at their own physical observation points. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TopPhysicalUpperStart
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 KernelGradient RemoteGradient PhysicalNeutralGradientTails
open MatchedOutgoingPhysicalGradient PhysicalTriggeredQuietUpperDifference MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- The physical derivative difference at the two observation points. The
model uses the original, unadjusted angle and the fixed receiver epsilon. -/
def SignedAt (q L K Cp Cg T : ℝ) (k : ℕ) (Ω : ℝ → Plane → ℝ)
    (μT μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (ψ v : ℝ) (XT XQ : Plane) : Prop :=
  let n := k+1
  let t := tau q L n*v
  let τ := tau q L k
  let dR := d q L k
  let σ := sigma q L k
  let γ := Gamma q L n/Gamma q L k
  let r := timeRatio q L k
  let s := r*v
  let age := t/τ
  let E := (eta q L n)^2
  let cExt := CanonicalClusterExteriorReferenceC1.reference T Ω (Gamma q L n) (μT n) 0 t
  let z := dR⁻¹ • XT-dR⁻¹ • cExt
  let D := ‖z‖
  let V := canonicalVelocity (ClusterEnergy.vorticity (fun i => Gamma q L n*strength i) (fun i => μT n i t))
  let UT := HierarchyNormalizedRemoteSplit.upper q L n k strength μT t
  let UQ := HierarchyNormalizedRemoteSplit.upper q L n k strength μQ t
  let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r ψ s)
  let rem := (19200*K^2+2048*Cp*(5*K+1))*(σ+(γ/σ)*s)/D*((r+s)+r*E)
  let mom := 6*((6*K+10)*Cg+2*Cp)*(E*(r+s)+320*(τ*h L^beta q)*(r*s+s^2))
  let imp := 1024*fullAgeConstant 4 K*Real.exp 64*(positionRatio q L k)^2*(r*age+age^2)
  let Aq := impulseConstant*(positionRatio q L k)^2*(r*age+age^2)
  let Pq := costConstant*r
  0 < D ∧ γ^2/D^4 ≤ 16*epsilon q L k ∧
    HasFDerivAt UT (fderiv ℝ V XT) XT ∧ HasFDerivAt UQ (fderiv ℝ UQ XQ) XQ ∧
    fderiv ℝ UT XT = fderiv ℝ V XT ∧
    ‖τ • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)-Q‖/epsilon q L k ≤
      16*(rem+mom+imp)+(32*Aq+192*Pq)

private theorem empty_deep (q L t : ℝ) (k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (x : Plane) :
    let n := k+1
    let U := HierarchyNormalizedRemoteSplit.upper q L n n strength μ t
    fderiv ℝ U x = 0 ∧ DeepEstimate q L 0 0 t n k μ x := by
  have he : HierarchyNormalizedRemoteSplit.upper q L (k+1) (k+1) strength μ t = fun _ => (0 : Plane) := by
    funext y
    simp only [HierarchyNormalizedRemoteSplit.upper,Finset.Ico_self,Finset.sum_empty]
  have hg : fderiv ℝ (HierarchyNormalizedRemoteSplit.upper q L (k+1) (k+1) strength μ t) =
      fun _ => (0 : Plane →L[ℝ] Plane) := by
    rw [he]
    funext y
    exact (hasFDerivAt_const (0 : Plane) y).fderiv
  dsimp only [DeepEstimate]
  rw [hg,he]
  simp [hasFDerivAt_const]
  rw [ContinuousLinearMap.opNorm_zero,mul_zero,zero_div]

private theorem at_points {q L B δ rn ap Rp Cp Cg K T : ℝ} {k : ℕ} {hq₀ : 1 < q}
    (hL : Real.log 8 ≤ L) (hT1 : T ≤ 1) (p : Parameters q L B (k+1)) (u : ℝ → VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) :
    let n := k+1
    let S := T/tau q L n
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    PhysicalStageEstimate T q L δ 0 4 rn ap Rp Cp Cg K n k Ω μ u 0 0 S ((eta q L n)^2) (Circle.exp ψ) →
    (∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t n k μQ) →
    ∀ v ∈ Icc (0:ℝ) S, ∀ XT ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω (tau q L n*v)+(R L k:Plane)) (2*δ*R L k),
      ∀ XQ ∈ Metric.closedBall (SourceRigidResidual.mean (fun i => center (μQ k i (tau q L n*v)))) (2*d q L k),
        SignedAt q L K Cp Cg T k Ω μ μQ u ψ v XT XQ := by
  dsimp only
  intro hStage hQuiet v hv XT hXT XQ hXQ
  let n := k+1
  let t := tau q L n*v
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  have hp := tau_pos q L n
  have htT : t ≤ T := (mul_comm _ _).le.trans ((le_div_iff₀ hp).mp hv.2)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hp.le hv.1,htT.trans hT1⟩
  have hRows := triggered_donor_rows p (u 0) he ψ (n:=k) le_rfl ht
  have hZ := empty_deep q L t k μ XT
  have h := signed_difference_at_closed_stage (μQ:=μQ) (CI:=0) (CB:=0) le_rfl hL hStage v hv XT XQ
  simp only [time,mul_zero,add_zero,zero_add] at h
  obtain ⟨hJet,hQ,hEq,hBound⟩ := h hXT hXQ (fun i => (hRows i).1) (fun i => (hRows i).2) hZ.2 (hQuiet t ht)
  have hAngle (r s : ℝ) : ReceiverCoefficient.actualMoment u r (Complex.arg ((Circle.exp ψ : Circle):Plane)) s =
      ReceiverCoefficient.actualMoment u r ψ s := by
    simp only [ReceiverCoefficient.actualMoment,Circle.exp_arg]
  have hP := hStage.2.2 v hv XT
  simp only [time,mul_zero,add_zero,zero_add] at hP
  have hDist := (hP hXT).2.2.2
  dsimp only [SignedAt]
  refine ⟨hDist.1,hDist.2.1,?_,hQ,?_,?_⟩
  · rw [hZ.1,add_zero] at hJet
    exact hJet
  · rw [hZ.1,add_zero] at hEq
    exact hEq
  · simpa only [hAngle,zero_mul,mul_zero,add_zero,zero_add] using hBound

/-- One positive common interval includes the original outgoing section,
the physical jets on their observation balls, and their values at the two
different material means. -/
def Comparison (q L δ rn ap Rp Cp Cg K : ℝ) (k : ℕ) (Ω : ℝ → Plane → ℝ)
    (μT μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (ψ : ℝ) : Prop :=
  let n := k+1
  ∃ T > 0, T ≤ 1 ∧
    Cg*((eta q L n)^2+HierarchyRemoteClockCapsC1.clockCap q L n*(T/tau q L n)) ≤ 1/8 ∧
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ n, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μT j i t y = 0) ∧
    PhysicalStageEstimate T q L δ 0 4 rn ap Rp Cp Cg K n k Ω μT u 0 0 (T/tau q L n) ((eta q L n)^2) (Circle.exp ψ) ∧
    ∀ v ∈ Icc (0:ℝ) (T/tau q L n),
      let t := tau q L n*v
      let XT := SourceRigidResidual.mean (fun i => center (μT k i t))
      let XQ := SourceRigidResidual.mean (fun i => center (μQ k i t))
      let b := TransportedCanonicalReference.reference T Ω t+(R L k:Plane)
      XT ∈ Metric.closedBall b (δ*R L k) ∧
      SignedAt q L K Cp Cg T k Ω μT μQ u ψ v XT XQ ∧
      ∀ x ∈ Metric.closedBall b (2*δ*R L k), ∀ y ∈ Metric.closedBall XQ (2*d q L k),
        SignedAt q L K Cp Cg T k Ω μT μQ u ψ v x y

/-- Any original tagged history on this genuine initial section pays the
signed comparison on the same interval. -/
theorem at_initial {q L B δ rn ap Rp Cp Cg K a C₀ : ℝ} {k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hSmall : 136*h L^beta q < δ)
    (hK : 16 ≤ K) (hCg : 1 ≤ Cg) (hCp : 1 ≤ Cp)
    (hRp : 0 < Rp) (hRrn : Rp < 3*rn/4) (hRap : Rp ≤ ap/64) (hap : ap ≤ 1/2)
    (hMargin : 3*(d q L (k+1)*rn) ≤ δ*R L (k+1)) (ha : a < 0)
    (p : Parameters q L B (k+1)) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (hQuiet : ∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t (k+1) k μQ) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    TopOutgoingInitialStage.InitialStage q L δ rn ap Rp Cp Cg K k Ω μ u ψ →
      Comparison q L δ rn ap Rp Cp Cg K k Ω μ μQ u ψ := by
  dsimp only
  intro hStart
  let n := k+1
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  obtain ⟨T,hT,hT1,hS,hBudget,hMacro,hStage,hFull⟩ := hStart
  have hp := tau_pos q L n
  have hEnd : tau q L n*(T/tau q L n)=T := by field_simp
  have hPhys := MatchedOutgoingPhysicalGradient.physical_on_stage
    (N:=n) (k:=k) (Tplus:=0) (Cgeometry:=4) (ta:=0) (sout:=0) (S:=T/tau q L n) le_rfl hT hT1
    hq hL hScale hδ hδmax hSmall le_rfl le_rfl hS (by simpa only [time,mul_zero,add_zero,zero_add] using hEnd.le)
    hK hCg (zero_le_one.trans hCp) le_rfl hBudget hRp hRrn hRap hap hMargin ha u hSource p he ψ (Circle.exp ψ)
  simp only [time,mul_zero,add_zero] at hPhys
  specialize hPhys hStage hFull hMacro
  refine ⟨T,hT,hT1,hBudget,hMacro,hPhys,?_⟩
  intro v hv
  let t := tau q L n*v
  have htT : t ∈ Icc (0:ℝ) T := ⟨mul_nonneg hp.le hv.1,(mul_comm _ _).le.trans ((le_div_iff₀ hp).mp hv.2)⟩
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htT.1,htT.2.trans hT1⟩
  have hk : k ≤ n := Nat.le_succ _
  obtain ⟨hF,_,_,_,_,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  let b := TransportedCanonicalReference.reference T (e ψ).vorticity t+(R L k:Plane)
  have hr := mul_nonneg hδ.le (R_pos L k).le
  have hObs : SourceRigidResidual.mean (fun i => center (μ k i t)) ∈ Metric.closedBall b (δ*R L k) := by
    apply NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i => center (μ k i t)) (d:=b) (R:=δ*R L k)
    intro i
    have hi := IntervalClusterEnergy.transported_patch_properties zero_lt_one hF (hTr k i) (hTags k hk i).1
      (hTags k hk i).2.1 (hTags k hk i).2.2.1 (hTags k hk i).2.2.2.1 ht
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hr
      (hMacro t htT k hk i)).2.2
  have hPoints := at_points hL hT1 p u he ψ μQ hPhys hQuiet v hv
  exact ⟨hObs,hPoints _ (Metric.closedBall_subset_closedBall (by linarith only [hr]) hObs)
    _ (Metric.mem_closedBall_self (mul_nonneg (by norm_num) (d_pos q L k).le)),hPoints⟩

/-- One selected large scale serves all cutoffs and original angles for the
actual quiet and triggered families. At their first receiver the physical
comparison starts at zero. The same histories retain their later measured
section estimates with the original fixed reference arc. -/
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
            (∀ k : ℕ, N=k+1 → Comparison q L δ rn ap Rp Cp Cg K k Ω μ
              (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ) ∧
            MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              ap threshold (min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)) uRef qSection N Ω μ
              fun k T ta sout S E rot =>
                PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrowth K N k Ω μ uOut ta sout S E rot := by
  obtain ⟨B,CQ,hCQ,Kprev,hPrev,hOuter⟩ := MatchedQuietTriggeredPhysicalFamily.exists_family
    hq hCfr hQuietCap0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase Kbase
  obtain ⟨Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,hInit⟩ :=
    TopOutgoingInitialStage.exists_threshold hq hδ hδmax hrn hap hapmax hrnmax B Kprev
  have hChain : Kprev ≤ K₀ := (le_max_right _ _).trans hK₀
  refine ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hPrev.trans hChain,?_⟩
  intro K hK
  obtain ⟨Cg,hCg,hStart⟩ := hInit K hK
  obtain ⟨a,ha,u,C₀,hC₀,hSource,hOut⟩ := hOuter K (hChain.trans hK)
  refine ⟨Cg,hCg,a,ha,u,C₀,hC₀,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,hTarget⟩ :=
    hOut hStar0 hStar16 hCi
  refine ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTaR,Tplus,hTplus,b,hb,hbTa,hTab,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeometry,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRt,Ctop,hCt,Gtop,hGt,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,?_⟩
  intro target htarget
  obtain ⟨threshold,hTh,hLate⟩ := hTarget target htarget
  refine ⟨threshold,hTh,?_⟩
  intro Lrequest
  obtain ⟨Lt,hLt,hAt⟩ := hStart a ha u C₀ hSource Lrequest
  obtain ⟨L,hL,hMargins,hNum,hFam⟩ := hLate Lt
  have htL := (le_max_right _ _).trans hL
  obtain ⟨hL8,hL2,hSmall,hSpace,hTopData⟩ := hAt L htL
  refine ⟨L,(max_le_max_left Lbase hLt).trans hL,hMargins,hNum,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,hHistory⟩ := hFam N
  refine ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,?_⟩
  intro ψ
  obtain ⟨hPrefix,hMeasured⟩ := hHistory ψ
  refine ⟨hPrefix,?_,hMeasured⟩
  intro k hk
  subst N
  have hStartHere := hTopData k p hPrimitive.2.1 ψ
  exact at_initial hq hL8 hL2 hδ hδmax hSmall ((le_max_left _ _).trans (hK₀.trans hK))
    hCg hCp hRp hRrn hRap hapmax (hSpace (k+1)) ha p u hSource hPrimitive.2.1 ψ _
    (hQuiet k (Nat.le_succ _)) hStartHere

end EulerLean.Patch.TopPhysicalUpperStart
