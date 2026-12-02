import EulerLean.Patch.CofinalOriginalAmplification
import EulerLean.Patch.OriginalFiniteFamilyPartition
import EulerLean.Patch.OriginalTerminalCentroidBounds
import EulerLean.Patch.OriginalFiniteDiskNorms
import EulerLean.Patch.TransportedDiskSupport

/-! Physical finite amplification on the original canonical unit slab.
The source's beyond-unit global extension is not asserted here. Support
is representative-invariant essential support, with explicit AE carriers. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalProposition67
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationFiniteShooting
open OriginalAmplificationTrace OriginalTimewiseCoreSupport OriginalFiniteFamilyData
open OriginalAmplificationMeasuredArc MaterialCombinedGeometricStop
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedAngularPatchC1 HierarchySourceCurrentWeightedDefectC1
open CanonicalSpatialRescaling
open SourceNormalizationJetsC1
open scoped ENNReal Topology

def coreConstant (s:Settings) (Ct:ℝ) : ℝ :=
  32+2*(max Ct (max s.C (max s.P.CArc s.P.Cpair))*(2:ℝ)^(2/5:ℝ))

/-- All conclusions are OUTPUT on the SAME actual original finite pair. -/
def PhysicalData {s:Settings} {N:ℕ} {hq₀:1<s.q}
    (f:FiniteFamily s N hq₀) (ψ T BRef Ccore δloc c₀:ℝ) : Prop :=
  T∈Ioo (0:ℝ) (1/4) ∧
  (∀κ:Compactness.Branch,Theorem12EvolutionConclusions (evolution f ψ κ)) ∧
  (∀κ:Compactness.Branch,∀t∈Icc (0:ℝ) 1,MemLp ((evolution f ψ κ).vorticity t) ⊤ volume) ∧
  (∀k<N,paddedCenters f ψ .trig k=paddedCenters f ψ .quiet k) ∧
  (∀κ:Compactness.Branch,Flow.ExactTransport ((evolution f ψ κ).vorticity)
    (SignedHierarchyData.finiteDatum s.q s.L (N+1) (paddedCenters f ψ κ)) (evolution f ψ κ).flow) ∧
  (∀κ:Compactness.Branch,∀k≤N,∀i:Fin 4,Flow.ExactTransport (f.tags ψ (branchMode κ) k i)
    (TranslatedDiskLp.density (a s.q s.L k) (paddedCenters f ψ κ k i)) (evolution f ψ κ).flow) ∧
  (∀mode:Fin 2,∀t∈Icc (0:ℝ) 1,∀n≤N,∀i:Fin 4,
    MemLp (f.tags ψ mode n i t) 1 volume ∧ MemLp (f.tags ψ mode n i t) ⊤ volume ∧
    (∀ᵐy∂(volume:Measure Plane),0≤f.tags ψ mode n i t y) ∧ (∫y:Plane,f.tags ψ mode n i t y)=1) ∧
  (∀κ:Compactness.Branch,∀t∈Icc (0:ℝ) 1,∀n≤N,∀i:Fin 4,
    SourceEssentialSupport.essentialSupport (f.tags ψ (branchMode κ) n i t)=
      CanonicalRegularFlow.forward (evolution f ψ κ).vorticity t ''
        Metric.closedBall (paddedCenters f ψ κ n i) (a s.q s.L n)) ∧
  (∀κ:Compactness.Branch,∀t∈Icc (0:ℝ) 1,
    f.vorticities ψ (branchMode κ) t=ᵐ[volume] (fun x=>∑k∈Finset.range (N+1),∑i:Fin 4,
      (Gamma s.q s.L k*ConfigurationField.strength i)*f.tags ψ (branchMode κ) k i t x)) ∧
  (∀n≤N,∀t∈Icc (0:ℝ) 1,
    |unstable s.q s.L n (f.tags ψ 0) t|≤BRef*ReferenceBox.width s.q s.L n ∧
    |stable s.q s.L n (f.tags ψ 0) t|≤BRef*ReferenceBox.width s.q s.L n) ∧
  physicalDifference s.q s.L 0 (f.tags ψ) T=s.hStar ∧
  (∀mode:Fin 2,
    |unstable s.q s.L 0 (f.tags ψ mode) T|≤2*s.hStar ∧
    |stable s.q s.L 0 (f.tags ψ mode) T|≤2*s.hStar ∧
    |action s.q s.L 0 (f.tags ψ mode) T-1|≤1/4 ∧
    ‖(CenteredChart.axesCLM (fun i=>center (f.tags ψ mode 0 i T))).2‖/d s.q s.L 0≤1/32 ∧
    ∀i j:Fin 4,i≠j→c₀*d s.q s.L 0≤‖center (f.tags ψ mode 0 i T)-center (f.tags ψ mode 0 j T)‖) ∧
  ∀mode:Fin 2,
    let Z:=TransportedCanonicalReference.reference 1 (f.vorticities ψ mode)
    Z 0=0 ∧ ∀t∈Icc (0:ℝ) T,
      HasDerivAt Z (canonicalVelocity (f.vorticities ψ mode t) (Z t)) t ∧
      ‖deriv Z t‖≤Ccore*h s.L^beta s.q ∧ ∀n≤N,∀i:Fin 4,
      let μ:=f.tags ψ mode n i t
      let S:=Metric.ball (center μ) (Ccore*d s.q s.L n*(eta s.q s.L n)^(1/45:ℝ)) ∩
        Metric.ball (Z t+(R s.L n:Plane)) (δloc*R s.L n)
      SourceEssentialSupport.essentialSupport μ⊆S ∧ ∀ᵐy∂(volume:Measure Plane),y∉S→μ y=0

theorem eventually_on_selected (b:Settings)
    (hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ)
    (hC:1≤b.C) (hh:0<b.hStar) (hEnt:∀i:Fin 2,0≤b.ent i) (hArc:0≤b.P.Tplus)
    (hc:b.c≤1/4) (hB:b.B=HierarchyQuietUnstableFacesC1.referenceConstant (2*b.C)) :
    ∀ᶠL:ℝ in atTop,let s:=atScale b L
    ∀ {C₀ ε η:ℝ}(degrees:Finset ℕ),QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees→
    HierarchyAllQuietOtherStopsC1.GenericOtherStopsData s.q L C₀ s.c s.δ s.rn s.C→
    ∀ {r:ℕ}{hq₀:1<s.q}(f:FiniteFamily s (r+1) hq₀) {Cb threshold arcTarget Rt Ct Gt:ℝ},
    1≤Ct→Data f Cb (HierarchyQuietSelectedScaledPhaseC1.eventConstant (2*s.C)) threshold arcTarget Rt Ct Gt→
    (∀ψ:ℝ,Theorem12EvolutionConclusions (f.triggered ψ))→
    ∀φ x,Selected f φ Ct x→s.Cs*OriginalSectionSchedule.duration s.q L 0 (r+1)<1/4→
    PhysicalData f (x-φ 0-Real.pi/4)
      (positiveTime f (fun y=>y-φ 0-Real.pi/4) 0 x) s.B (coreConstant s Ct) (2*s.δ) (1/2) := by
  filter_upwards [OriginalTerminalCentroidBounds.eventually_on_retained b hGeom hC hh hEnt hArc] with L hTerminal
  let s:=atScale b L
  dsimp only
  intro C₀ ε η degrees hNum hGeneric r hq₀ f Cb threshold arcTarget Rt Ct Gt hCt hData hEvolution φ x hSelected hSch
  obtain ⟨hQ,hTag,hLower,hMean,hComp,hConc,hBudget,hStable,hOffset,hOrd,hReady,hTop⟩:=hData
  obtain ⟨hx,hTrace,hT,hD,hBefore,hCore,hRefQ,hRefT⟩:=hSelected
  let shoot:=fun y:ℝ=>y-φ 0-Real.pi/4
  let ψ:=shoot x
  let T:=positiveTime f shoot 0 x
  let M:=max Ct (max s.C (max s.P.CArc s.P.Cpair))*(2:ℝ)^(2/5:ℝ)
  have hM:0<M:=mul_pos (zero_lt_one.trans_le (hCt.trans (le_max_left _ _))) (Real.rpow_pos_of_pos (by norm_num) _)
  have hr32:s.rn≤1/32:=by change b.rn≤1/32;linarith only [hGeom.radius_le,hGeom.separation_le]
  have hQuiet:=OriginalQuietQuantitativeSupport.on_original_quiet hr32 hc hB.le degrees hNum hQ hBudget hGeneric
  have hTerm:=hTerminal f (Nat.zero_lt_succ r) degrees hNum hQ hTag hLower hBudget Cb hStable
    (fun t ht=>⟨(hQuiet.2 (0:Fin ((r+1)+1)) t ht).2.1,(hQuiet.2 (0:Fin ((r+1)+1)) t ht).2.2.2⟩) shoot hTrace hSch
  have hRef (mode:Fin 2):OriginalAmplificationReference.Bounds s.q L s.δ T (r+1)
      (f.vorticities ψ mode) (f.tags ψ mode):=by
    fin_cases mode
    · exact ⟨hRefQ.1,fun t ht=>hRefQ.2 t ⟨ht.1,ht.2.trans (hT.2.le.trans (by norm_num))⟩⟩
    · exact hRefT
  have hNow (mode:Fin 2)(t:ℝ)(ht1:t∈Icc (0:ℝ) 1)(n:ℕ)(hn:n≤r+1)(i:Fin 4):
      MemLp (f.tags ψ mode n i t) 1 volume ∧ MemLp (f.tags ψ mode n i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤f.tags ψ mode n i t y) ∧ (∫y:Plane,f.tags ψ mode n i t y)=1:=by
    fin_cases mode
    · have hp:=QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 f.p
      have hs:=hp.2.2.2.2.2.2.1 n hn i
      have ha:=ActiveTransportTransfer.properties_of_original_transport (hp.1.inverse_at t ht1)
        (hp.2.2.2.2.2.1 n i t ht1) (memLp_one_iff_integrable.mp hs.1) hs.2.2.1
      exact ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hp.1 (hp.2.2.2.2.2.1 n i) hs.1 t ht1).1,
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hp.1 (hp.2.2.2.2.2.1 n i) hs.2.1 t ht1).1,
        ha.2.1,ha.2.2.trans hs.2.2.2.1⟩
    · have hp:=TriggeredHierarchyFiniteTagDataC1.properties f.p (s.u 0) hTag ψ
      have hs:=hp.2.2.2.2.2.2.1 n hn i
      have ha:=ActiveTransportTransfer.properties_of_original_transport (hp.1.inverse_at t ht1)
        (hp.2.2.2.2.2.1 n i t ht1) (memLp_one_iff_integrable.mp hs.1) hs.2.2.1
      exact ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hp.1 (hp.2.2.2.2.2.1 n i) hs.1 t ht1).1,
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hp.1 (hp.2.2.2.2.2.1 n i) hs.2.1 t ht1).1,
        ha.2.1,ha.2.2.trans hs.2.2.2.1⟩
  have hQuietAxes (n:Fin ((r+1)+1))(t:ℝ)(ht:t∈Icc (0:ℝ) 1):axes s.q L n (f.tags ψ 0) t=
      CenteredChart.axesCLM (QuietHierarchyEulerParameterFamily.normalizedCenters f.quiet f.p t n):=by
    apply congrArg CenteredChart.axesCLM
    funext i
    have hm:=((hBudget n t 0 (by simpa only [time,mul_zero,add_zero] using ht)).1 i).2.2.1
    simpa only [s,atScale,axes,SourceNormalizationExteriorC1.components,time,mul_zero,add_zero,FiniteFamily.tags,ite_true,
      QuietHierarchyInitialCarrier.tag,dif_pos (Nat.le_of_lt_succ n.isLt),QuietHierarchyEulerParameterFamily.radii,
      QuietHierarchyEulerParameterFamily.normalizedCenters,CorrectedEnergyStatic.center,Fin.eta,SourceNormalizationExteriorC1.components] using hm
  have hE (κ:Compactness.Branch):Theorem12EvolutionConclusions (evolution f ψ κ):=by
    cases κ
    · exact hQ.1 f.p
    · exact hEvolution ψ
  have hInitial (κ:Compactness.Branch):MemLp (initialDatum f ψ κ) 1 volume ∧ MemLp (initialDatum f ψ κ) ⊤ volume:=by
    rw [datum_eq_finiteDatum]
    exact ⟨OriginalFiniteDiskNorms.mem_finite _ _ _ _ _,OriginalFiniteDiskNorms.mem_finite _ _ _ _ _⟩
  unfold PhysicalData
  refine ⟨hT,hE,?_,fun k hk=>centers_eq_below f ψ k hk,fun κ=>OriginalFiniteFamilyPartition.total_transport f ψ κ,
    fun κ k hk i=>OriginalFiniteFamilyPartition.tag_transport f ψ κ k hk i,
    hNow,?_,
    fun κ t ht=>OriginalFiniteFamilyPartition.at_time f ψ κ t ht,?_,hD,?_,?_⟩
  · intro κ t ht
    refine ⟨((evolution f ψ κ).vorticity_l1.memLp t ht).aestronglyMeasurable,?_⟩
    rw [(hE κ).finite_norms ⊤ le_top (hInitial κ).2.eLpNorm_lt_top t ht]
    exact (hInitial κ).2.eLpNorm_lt_top
  · intro κ t ht n hn i
    exact TransportedDiskSupport.canonical_tag_support hGeom.exponent (evolution f ψ κ)
      (hInitial κ).1 (hInitial κ).2 (a_pos s.q L n) (paddedCenters f ψ κ n i)
      (OriginalFiniteFamilyPartition.tag_transport f ψ κ n hn i) t ht
  · intro n hn t ht
    let nf:Fin ((r+1)+1):=⟨n,Nat.lt_succ_of_le hn⟩
    have hw:0≤ReferenceBox.width s.q L n:=add_nonneg
      (mul_nonneg (tau_pos s.q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
    constructor
    · change |ContinuousUnstableObservable.value (axes s.q L n (f.tags ψ 0) t).1|≤_
      rw [hQuietAxes nf t ht]
      exact hQ.2.2.2.2.2.2.2.2.2.1 t ht nf
    · have hBox:=interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 t ht nf).1
      change |stable s.q L n (f.tags ψ 0) t|≤s.B*ReferenceBox.width s.q L n
      have he:stable s.q L n (f.tags ψ 0) t=ActualSaddle.V (axes s.q L n (f.tags ψ 0) t).1.1
          (axes s.q L n (f.tags ψ 0) t).1.2:=(SourceQuietChartPaths.coordinates hBox).2.1
      rw [he]
      exact (hStable n hn t ht).1.trans (mul_le_mul_of_nonneg_right (by
        change HierarchySourceStableBoundC1.stableConstant (2*b.C)≤b.B
        rw [hB];unfold HierarchyQuietUnstableFacesC1.referenceConstant;linarith) hw)
  · intro mode
    have h:=(hTerm.2.2 mode)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i j hij=>by simpa only [s,atScale,shoot,div_eq_mul_inv,mul_comm,one_mul] using h.2.2.2.2 i j hij⟩
  · intro mode
    refine ⟨(hRef mode).1,?_⟩
    intro t ht
    refine ⟨((hRef mode).2 t ht).1,?_,?_⟩
    · exact ((hRef mode).2 t ht).2.1.trans (mul_le_mul_of_nonneg_right
        (show (32:ℝ)≤coreConstant s Ct by change 32≤32+2*M;linarith only [hM])
        (Real.rpow_nonneg (h_pos L).le _))
    intro n hn i
    have hC:CoreAt s.q L M n (f.tags ψ mode n i t):=by
      fin_cases mode
      · exact OriginalTimewiseCoreSupport.mono ((hQuiet.2 ⟨n,Nat.lt_succ_of_le hn⟩ t
          ⟨ht.1,ht.2.trans (hT.2.le.trans (by norm_num))⟩).1 i)
          (mul_le_mul_of_nonneg_right ((le_max_left s.C _).trans (le_max_right Ct _)) (by positivity))
      · exact hCore t ht n hn i
    have hRad:M*d s.q L n*(eta s.q L n)^(1/45:ℝ)<coreConstant s Ct*d s.q L n*(eta s.q L n)^(1/45:ℝ):=by
      change M*d s.q L n*(eta s.q L n)^(1/45:ℝ)<(32+2*M)*d s.q L n*(eta s.q L n)^(1/45:ℝ)
      nlinarith only [mul_pos (mul_pos hM (d_pos s.q L n)) (Real.rpow_pos_of_pos (eta_pos s.q L n) (1/45:ℝ)),
        mul_pos (d_pos s.q L n) (Real.rpow_pos_of_pos (eta_pos s.q L n) (1/45:ℝ))]
    have hMac:s.δ*R L n<(2*s.δ)*R L n:=by
      have hp:0<s.δ:=hGeom.macro_pos
      nlinarith only [mul_pos hp (R_pos L n)]
    have hSupp:SourceEssentialSupport.essentialSupport (f.tags ψ mode n i t)⊆
        Metric.ball (center (f.tags ψ mode n i t)) (coreConstant s Ct*d s.q L n*(eta s.q L n)^(1/45:ℝ)) ∩
        Metric.ball (TransportedCanonicalReference.reference 1 (f.vorticities ψ mode) t+(R L n:Plane)) ((2*s.δ)*R L n):=by
      intro y hy
      exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hC.2 hy)).trans_lt hRad),
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (((hRef mode).2 t ht).2.2 n hn i hy)).trans_lt hMac)⟩
    refine ⟨hSupp,?_⟩
    have hp:=hNow mode t ⟨ht.1,ht.2.trans (hT.2.le.trans (by norm_num))⟩ n hn i
    exact (SourceEssentialSupport.ae_zero_outside hp.1.aestronglyMeasurable hp.2.2.1).mono
      (fun y hy hout=>hy (fun hin=>hout (hSupp hin)))

/-- One fixed hierarchy scale before EVERY positive cutoff. The original
Euler evolutions, lower initial disks and transported tags are retained. -/
theorem exists_family {q:ℝ} (hq:3≤q) (Lbase:ℝ) :
    ∃b:Settings,CofinalOriginalAmplification.Choices q
      (max 1 HierarchySourceDefectBoundC1.shapeConstant) (1/64) (1/16) (1/512) (1/2) (1/128) b ∧
    ∃Ccore>0,∃L≥Lbase,∃hq₀:1<b.q,
      ∀N:ℕ,1≤N→∃f:FiniteFamily (atScale b L) N hq₀,∃ψ T:ℝ,
        PhysicalData f ψ T b.B Ccore (1/64) (1/2) := by
  have hg:OriginalDonorScaleChoice.Admissible q (1/512) (1/2) (1/128):=
    ⟨hq,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨b,hChoices,η,hη,Cb,hCb,Rt,hRt,Ct,hCt,Gt,hGt,arcTarget,hTarget,threshold,hThreshold,hq₀,hChoose⟩:=
    CofinalOriginalAmplification.exists_family hq le_rfl (by norm_num : (0:ℝ)<1/64) (by norm_num)
      (by norm_num : (0:ℝ)<1/16) (by norm_num) 1 zero_lt_one (by norm_num : (0:ℝ)<1/128) (by norm_num)
      (by norm_num : (0:ℝ)<1/512) (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num) ∅ Lbase
  have hKeep:=hChoices
  obtain ⟨hqeq,hCfr,hheq,hceq,hrneq,hapeq,hδeq,hC,hB,hEnt,hAdm,hK,hMode,a,ha,C₀,hC₀,hSource,hRef⟩:=hKeep
  have hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ:=by
    rw [hqeq,hrneq,hapeq,hδeq];exact hg
  have hh:0<b.hStar:=by rw [hheq];norm_num
  have hc:b.c≤1/4:=by rw [hceq];norm_num
  have he (i:Fin 2):0≤b.ent i:=(hMode i).2.2.1.le
  have hp:=hRef
  obtain ⟨_,_,hTa,_,hLong,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hp
  have hPlus:0≤b.P.Tplus:=(hTa.trans hLong).le
  obtain ⟨L₀,hLater⟩:=eventually_atTop.1 (eventually_on_selected b hGeom hC hh he hPlus hc hB)
  obtain ⟨L,hL,hNum,hGeneric,hSch,hAt⟩:=hChoose L₀
  have hL0:L₀≤L:=(le_max_right _ _).trans hL
  have hPos:0<coreConstant b Ct:=by
    unfold coreConstant
    have hm:0<max Ct (max b.C (max b.P.CArc b.P.Cpair))*(2:ℝ)^(2/5:ℝ):=
      mul_pos (zero_lt_one.trans_le (hCt.trans (le_max_left Ct _))) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2/5:ℝ))
    linarith only [hm]
  refine ⟨b,hChoices,coreConstant b Ct,hPos,L,(le_max_left _ _).trans hL,hq₀,?_⟩
  intro N hN
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  obtain ⟨f,hData,hEvolution,φ,x,hInitial,hSelected⟩:=hAt r
  have h:=hLater L hL0 ∅ hNum hGeneric f hCt hData hEvolution φ x hSelected (hSch 0 (r+1))
  refine ⟨f,x-φ 0-Real.pi/4,positiveTime f (fun y=>y-φ 0-Real.pi/4) 0 x,?_⟩
  simpa only [atScale,coreConstant,hδeq,show (2:ℝ)*(1/128)=1/64 by norm_num] using h

end EulerLean.Patch.OriginalProposition67
