import EulerLean.Patch.HierarchyOutgoingPairGroupedCostC1
import EulerLean.Patch.TriggeredHierarchyCommonInitialGeometryC1
import EulerLean.Patch.TriggeredHierarchyInitialConcentrationC1
import EulerLean.Patch.TriggeredHierarchyTopOutgoingMatchingC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Patch.CanonicalClusterExteriorReferenceRestrictionC1
import EulerLean.Euler.IntervalFlowRestriction

/-!
# A genuine positive top outgoing comparison of the original triggered history

Printed23,41--44,69. ONE outgoing factory selects the pair constants
before K and Cstar, and before every scale, cutoff and original history.
The SAME actual common geometric prefix supplies all spatial hypotheses.
Original flows, tags and references are restricted by proved identities;
the physical-zero disks, age, phase and initial signed impulse are kept.
This is initialization on a positive prefix, without a future nonexit claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopOutgoingPrefixC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 HierarchyOutgoingPairImpulseGrowthC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The full literal factory conclusion; this is an OUTPUT only. -/
def ComparisonData (q L rn ap Rpair Cpair Cstar K T:ℝ) (N:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Ω:ℝ→Plane→ℝ) (u:ℝ→VortexState) (qrot:Circle):Prop:=
  let tin:ℝ:=0
  let S:=T/Scales.tau q L N
  let E:=(Scales.eta q L N)^2
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let η:=Scales.eta q L N
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ N)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L N
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) tin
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
    HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds d τ tin Rpair Cpair η S (tin/τ) (μ N) ν ∧
  0<Md ∧ Md*S≤1 ∧
  (∀s∈Icc (0:ℝ) S,∀i,
    Integrable (fun x:Plane=>μ N i (time tin τ s) x • x) volume ∧
    Integrable (fun x:Plane=>ν i s x • x) volume ∧
    y s i=d⁻¹ • TransportMoment.centroid (μ N i) (time tin τ s)) ∧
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
  (∀nPrev:ℕ,N=nPrev+1→∀σ∈Icc (0:ℝ) S,
    time tin τ σ∈Ioo (0:ℝ) T→HierarchyOutgoingPairImpulseRateC1.ImpulseRateData q L N nPrev μ tin K σ) ∧
  (∀nPrev:ℕ,N=nPrev+1→∀σ∈Icc (0:ℝ) S,StageGrowthData q L nPrev μ tin K σ) ∧
  ∀σ∈Icc (0:ℝ) S,HierarchyOutgoingPairGroupedCostC1.GroupedCostData q L N μ tin K σ

theorem exists_constants {rn ap:ℝ} (hrn:0<rn) (hap:0<ap)
    (hapmax:ap≤1/2) (hrnmax:rn≤ap/64):
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∀K:ℝ,16≤K→∃Cstar≥1,
      ∀{q L B δ a:ℝ} {N:ℕ} {hq0:1<q},
      3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0<δ→δ≤1/64→136*Scales.h L^Scales.beta q<δ→
      (∀k:ℕ,B*Scales.ReferenceBox.width q L k<1/16)→
      (∀k≤N,Scales.eta q L k<ηPair)→
      Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K≤δPair→
      Cstar*((Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)≤1/8→
      a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀p:Parameters q L B N,
      (∀k:ℕ,Scales.a q L k+max 2 ‖ConfigurationField.centralState (u 0).1 (u 0).2‖*
        Scales.d q L k≤δ*Scales.R L k/2)→
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ:ℝ,
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0)
      ∃T:ℝ,0<T ∧ T≤1 ∧ 0<T/Scales.tau q L N ∧
        (∀t∈Icc (0:ℝ) T,
          TransportedCanonicalReference.reference T Ω t=TransportedCanonicalReference.reference 1 Ω t ∧
          CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
            CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0 ∧
        ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ):=by
  obtain ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax (by norm_num : (0:ℝ)≤2)
  refine ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K (ap/2) hK (half_pos hap) (by linarith only [hapmax])
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hb hEta hCost hGrowth ha u hu hA hV hU hC hR0 hDir p hMargin e he ψ
  dsimp only
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  have hd:0<d:=Scales.d_pos q L N
  have hτ:0<τ:=Scales.tau_pos q L N
  have hrn64:rn≤1/64:=by linarith only [hrnmax,hapmax]
  have hηrn (k:Fin (N+1)) (hk:(k:ℕ)<N):Scales.eta q L k<rn:=
    ((hEta k hk.le).trans hηPR).trans (hRrn.trans_le (by linarith only [hrn]))
  obtain ⟨_hcGap,T,hT,hT1,hGeom⟩:=TriggeredHierarchyCommonInitialGeometryC1.exists_prefix
    hq (Scales.L_pos_of_log_eight_le hL).le hδ hrn hrn64 hCpair hb hηrn ha hK hap
    (by linarith only [hapmax]) ((hEta N le_rfl).trans hηPR) hapmax
    (by linarith only [hRap]) u (fun t ht=>(hu t ht).2) (fun t ht=>(hu t ht).1)
    hA hV hU hC hR0 p hMargin he ψ
  have hGap:min (1/4:ℝ) (ap/2)=ap/2:=min_eq_right (by linarith only [hapmax])
  simp only [hGap] at hGeom
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPart,htr,hTag,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hFlowT:=hflow.restrict hT.le hT1
  have hΩTrT:=hΩtr.restrict hT1
  have hTagTrT (k:ℕ) (i:Fin 4):Flow.ExactTransportOn T (μ k i) (μ0 k i) (e ψ).flow:=
    (htr k i).restrict hT1
  have hμT (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hTag k hk i).2.2.2.2.2 hT1
  have hZ:=TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hflow hΩtr hΩ1 hΩTop
  have hcRef:=CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hT hT1
    hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L N) (μ N) (μ0 N)
    (htr N) (fun i=>(hTag N le_rfl i).1) (fun i=>(hTag N le_rfl i).2.1)
    (fun i=>(hTag N le_rfl i).2.2.2.2.1) (fun i=>(hTag N le_rfl i).2.2.2.2.2)
    (tout:=0) ⟨le_rfl,hT.le⟩
  let S:=T/τ
  have hS:0<S:=div_pos hT hτ
  have hEnd:0+τ*S=T:=by dsimp only [S];field_simp;ring
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0:=by
    have hh:=((hGeom t ht).2.1 k hk i).1
    rw [hZ t ht]
    filter_upwards [hh] with x hx hout
    have hm:3*δ*Scales.R L k/4≤δ*Scales.R L k:=by
      nlinarith only [mul_pos hδ (Scales.R_pos L k)]
    exact hx (fun hin=>hout (Metric.closedBall_subset_closedBall hm hin))
  have hPoint (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      (ap/2)*d≤‖centroid (μ N 0) t-centroid (μ N 2) t‖ ∧
      (ap/2)*d≤‖centroid (μ N 1) t-centroid (μ N 3) t‖:=by
    have hh:=(hGeom t (Ioo_subset_Icc_self ht)).2.2.1
    constructor
    · exact (mul_le_mul_of_nonneg_right (half_le_self hap.le) hd.le).trans (hh 0 2 (by decide))
    · exact (mul_le_mul_of_nonneg_right (half_le_self hap.le) hd.le).trans (hh 1 3 (by decide))
  have hPatch (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i j:Fin 4) (hij:i≠j):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/2)*d≤‖centroid (μ N i) t-x‖:=by
    have hh:=(hGeom t (Ioo_subset_Icc_self ht)).2.2.2.2 i j
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
    simpa only [μ,d,TransportMoment.centroid,CorrectedEnergyStatic.center,div_mul_eq_mul_div] using hh
  have hDisjoint:Disjoint ({0,2}:Finset (Fin 4)) {1,3}:=by decide
  have hPatch02 (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈({0,2}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({1,3}:Finset (Fin 4))):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/2)*d≤‖centroid (μ N i) t-x‖:=by
    apply hPatch t ht i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hi hj
  have hPatch13 (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈({1,3}:Finset (Fin 4)))
      (j:Fin 4) (hj:j∈({0,2}:Finset (Fin 4))):
      ∀ᵐx∂(volume:Measure Plane),μ N j t x≠0→(ap/2)*d≤‖centroid (μ N i) t-x‖:=by
    apply hPatch t ht i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint hj hi
  have hSame (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (k:ℕ) (hk:k∈(Finset.range (N+1)).erase N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),μ k i t x≠0→∀j∈Finset.univ.erase i,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→(ap/2)*Scales.d q L k≤‖x-z‖:=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
    exact ((hGeom t (Ioo_subset_Icc_self ht)).1 k hkN).2.2 i
  have hLocal (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ N i) t) (d*Rpair)→μ N i t x=0:=by
    have hh:=(hGeom t ht).2.2.2.1 i
    exact hh.mono fun x hx hout=>hx (fun hin=>hout (Metric.ball_subset_closedBall hin))
  have hSep (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4) (_hi:i∈({0,2}:Finset (Fin 4)))
      (j:Fin 4) (_hj:j∈({1,3}:Finset (Fin 4))):
      ap*d≤‖centroid (μ N i) t-centroid (μ N j) t‖:=by
    apply (hGeom t ht).2.2.1 i j
    intro heq
    subst j
    exact Finset.disjoint_left.mp hDisjoint _hi _hj
  have hPair02 (t:ℝ) (ht:t∈Icc (0:ℝ) T):ap*d≤‖centroid (μ N 0) t-centroid (μ N 2) t‖:=
    (hGeom t ht).2.2.1 0 2 (by decide)
  have hPair13 (t:ℝ) (ht:t∈Icc (0:ℝ) T):ap*d≤‖centroid (μ N 1) t-centroid (μ N 3) t‖:=
    (hGeom t ht).2.2.1 1 3 (by decide)
  have hmargin:3*(d*rn)+d*Rpair<ap*d:=by
    have hh:3*rn+Rpair<ap:=by linarith only [hRrn,hrnmax,hap]
    nlinarith only [mul_lt_mul_of_pos_left hh hd]
  have hMacroMargin:2*d≤δ*Scales.R L N:=by
    have hh:=hMargin N
    have hCv:2≤max 2 ‖ConfigurationField.centralState (u 0).1 (u 0).2‖:=le_max_left _ _
    have haa:0≤Scales.a q L N:=(Scales.a_pos q L N).le
    have hδR:0≤δ*Scales.R L N:=(mul_pos hδ (Scales.R_pos L N)).le
    nlinarith only [hh,mul_le_mul_of_nonneg_right hCv hd.le,haa,hδR]
  have hrmax:3*(d*rn)≤δ*Scales.R L N:=by
    have hh:3*rn≤2:=by linarith only [hrn64]
    exact (by nlinarith only [mul_le_mul_of_nonneg_left hh hd.le] : 3*(d*rn)≤2*d).trans hMacroMargin
  have hInit:=TriggeredHierarchyInitialConcentrationC1.at_zero p (u 0) he ψ N le_rfl
    ((hEta N le_rfl).trans hηP1).le
  have hDisk (i:Fin 4):μ0 N i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L N)
      (x-TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (⟨N,Nat.lt_succ_self N⟩,i)):=by
    exact Eventually.of_forall fun x=>by
      simp only [μ0,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos (le_refl N),
        TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
        TranslatedDiskLp.density,sub_eq_add_neg]
  have hClock:=HierarchyRemoteClockCapsC1.stage_duration (q:=q) (L:=L) (n:=N)
    (tin:=0) (by norm_num) hS.le hEnd.le hT1
  have hGrowthSmall:Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*S)≤1/8:=
    (mul_le_mul_of_nonneg_left
      (by linarith only [hClock.2.1] : (Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*S≤
        (Scales.eta q L N)^2+320*Scales.h L^Scales.beta q)
      (le_trans zero_le_one hCstar)).trans hGrowth
  have hEmax:(Scales.eta q L N)^2≤1:=by
    have hPower:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
    have hSq:0≤(Scales.eta q L N)^2:=sq_nonneg _
    nlinarith only [hGrowth,hCstar,hSq,hPower]
  have hMatching:=TriggeredHierarchyTopOutgoingMatchingC1.at_zero p u he ψ
  have hEv0:=hMatching.2.2.2.2.2.2.1
  have hEm0:=hMatching.2.2.2.2.2.2.2
  have hComparison:=hGiven hT hT1 hq hL hScale hδ hδmax hSmall hmargin le_rfl hrmax
    hFlowT hΩTrT hΩ1 hΩTop μ μ0 (fun k hk i=>hTagTrT k i) (Eventually.of_forall (congrFun hPart))
    (fun k hk i=>(hTag k hk i).1) (fun k hk i=>(hTag k hk i).2.1)
    (fun k hk i=>(hTag k hk i).2.2.1) (fun k hk i=>(hTag k hk i).2.2.2.1)
    (fun k hk i=>(hTag k hk i).2.2.2.2.1) hμT hCarrier hPoint hPatch02 hPatch13 hSame hLocal hSep
    0 (by norm_num) hS hEnd.le (mul_pos hap hd) (mul_pos hap hd) hPair02 hPair13 hMacroMargin
    (fun i=>TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (⟨N,Nat.lt_succ_self N⟩,i)) hDisk
    (fun i=>(hInit i).2.2.2.2.2.2.2.1)
    (by intro i;simpa only [μ,TransportMoment.centroid,CorrectedEnergyStatic.center,zero_div,add_zero,mul_one] using (hInit i).2.2.2.2.2.2.2.2.2.2.2.1)
    (by intro i;simpa only [μ,TransportMoment.centroid,CorrectedEnergyStatic.center,zero_div] using (hInit i).2.2.2.2.2.2.2.2.2.2.2.2.2)
    (hEta N le_rfl) hCost ha u hu hA hV hU hC hR0 hDir (Circle.exp ψ)
    ((Scales.eta q L N)^2) le_rfl hEmax hGrowthSmall
  have hEvT:=hEv0
  have hEmT:=hEm0
  rw [←hcRef 0 ⟨le_rfl,hT.le⟩] at hEmT
  have hResult:=hComparison hEvT (by simpa only [time,mul_zero,add_zero] using hEmT)
  have hImpulse:=TriggeredHierarchyFiniteTagDataC1.initial_impulse p (u 0) he ψ N le_rfl
  exact ⟨T,hT,hT1,hS,fun t ht=>⟨hZ t ht,hcRef t ht⟩,hImpulse.2.1,hImpulse.2.2,hResult⟩

end EulerLean.Patch.TriggeredHierarchyTopOutgoingPrefixC1
