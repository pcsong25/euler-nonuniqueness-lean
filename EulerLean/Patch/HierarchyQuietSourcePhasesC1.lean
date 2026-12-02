import EulerLean.Patch.HierarchyQuietSourceGraphParametersC1
import EulerLean.Patch.CanonicalQuietSourcePhaseC1
import EulerLean.Patch.QuietHierarchyFiniteTagDataC1
import EulerLean.Patch.QuietHierarchyInitialDataC1

/-!
# Zero-anchored phases of the SAME selected actual quiet hierarchy

Source PDF12,23,46--47,68--69. The actual ONE-L quiet-family producer is
called ONCE. Its ENTIRE constants/margins/graph-cap, selected Euler family,
original total/tag maps, literal initial data and closed non-U conclusions
are retained. Each existing selected quiet source then has one actual
closed-AC/interior-C1 common phase with EXACTZERO initial value and the
full original axes/relative-offset inverseTuple at every closed query.

The interval is the genuine S=1/tau_n>0 with tau_n*S=1, tin=0. Physical
queries are EXACTLY tau_n*s; original raw normalized density centers are
used. Initial first moments and the actual chart come from TagData before
the phase producer applies. axesCLM consists of TWO half-differences and
the pair-midpoint DIFFERENCE, not the global arithmetic mean. All three
cancel a common macro translation; its initial offset0 is therefore a
proved identity, with no change of physical origin or zeroing of a mean.

No stopped source geometry, initial chart, phase, current norm or jet is
supplied by the caller. The SAME actual quiet selector has already proved
its geometry. Phases are per selected source curve AFTER L/N/history;
no joint parameter lift, endpoint jet, rigid frequency, relative forcing,
triggered crossing or staged construction is inferred.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSourcePhasesC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

private theorem phase_data {q L B δ:ℝ} {N:ℕ} {hq:1<q}
    {e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq (initial q L B p)}
    (he:TagData e) (hPrefix:QuietHierarchyInitialCarrier.PrefixData e δ)
    (hb:∀n:ℕ,B*Scales.ReferenceBox.width q L n<1/16)
    (p:Parameters q L B N) (n:Fin (N+1))
    (hBox:∀t∈Icc (0:ℝ) 1,CenteredChart.axesCLM (fun j=>center
      (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (QuietHierarchyInitialCarrier.tag e p n j t)))∈SourceQuietChartClosure.sourceBox) :
    let S:=1/Scales.tau q L n
    let μ:=QuietHierarchyInitialCarrier.tag e p n
    let γ:=fun s=>CenteredChart.axesCLM (fun j=>center
      (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j (Scales.tau q L n*s))))
    let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
    let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
    let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
    let ξ:=fun s=>(γ s).2
    AbsolutelyContinuousOnInterval γ 0 S ∧ ContDiffOn ℝ 1 γ (Ioo 0 S) ∧
    ∃θ:ℝ→ℝ,AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc 0 S) ∧
      θ 0=0 ∧ ContDiffOn ℝ 1 θ (Ioo 0 S) ∧
      (∀s∈Icc (0:ℝ) S,
        (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (θ s+SourceCommonPhasePaths.relativePhase (γ s).1/2) ∧
        (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (θ s-SourceCommonPhasePaths.relativePhase (γ s).1/2)) ∧
      (∀s∈Icc (0:ℝ) S,γ s=FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
      (∀s∈Ioo (0:ℝ) S,HasDerivAt θ
        (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
          (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s) ∧
      AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
        AbsolutelyContinuousOnInterval V 0 S :=by
  dsimp only
  have hn:n.val≤N:=Nat.le_of_lt_succ n.isLt
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,_hPart,htr,hInitial,_hZero⟩:=
    QuietHierarchyFiniteTagDataC1.properties he hPrefix p
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) (1/Scales.tau q L n)) :
      Scales.tau q L n*s∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (Scales.tau_pos q L n).le hs.1,
      by simpa only [mul_comm] using (le_div_iff₀ (Scales.tau_pos q L n)).mp hs.2⟩
  have hInit:CenteredChart.axesCLM (fun j=>center
      (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (QuietHierarchyInitialCarrier.tag e p n j 0)))=
      FullChartSmooth.inverseTuple ((1,p.val n,0),(0,0)) := by
    simpa only [QuietHierarchyInitialCarrier.tag,dif_pos hn,radii] using
      (QuietHierarchyInitialDataC1.actual_initial_chart he hb p n).2.1
  have hp:|p.val n|≤1/16:=(p.property n).trans (hb n).le
  have hPhase:=CanonicalQuietSourcePhaseC1.source_data (by norm_num : (0:ℝ)<1)
    (Scales.d_pos q L n) (Scales.tau_pos q L n) (one_div_pos.mpr (Scales.tau_pos q L n))
    (tin:=0) (by norm_num) (by simp only [zero_add,mul_one_div_cancel (Scales.tau_pos q L n).ne',le_refl])
    hflow hΩtr hΩ1 hΩTop (QuietHierarchyInitialCarrier.tag e p n)
    (QuietHierarchyInitialCarrier.initialTag q L B p n) (fun j=>htr n j)
    (fun j=>(hInitial n hn j).1) (fun j=>(hInitial n hn j).2.1)
    (fun j=>(hInitial n hn j).2.2.2.2.1) (fun j=>(hInitial n hn j).2.2.2.2.2)
    (p.val n) hp (by simpa only [SourceNormalizationJetsC1.time,mul_zero,zero_add] using hInit)
    (fun s hs=>by simpa only [SourceNormalizationJetsC1.time,zero_add] using hBox _ (hTime s hs))
  simpa only [SourceNormalizationJetsC1.time,zero_add] using hPhase.2

theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∀ηcmp Tcmp Csched J:ℝ,0<ηcmp→0<Tcmp→0≤Csched→0≤J→
    ∀ L₀ : ℝ, ∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,Scales.eta q L n<r/2) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑' n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀ n:ℕ,BRef*Scales.ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,Scales.a q L n+2*Scales.d q L n≤δ*Scales.R L n/2) ∧
      (∀ n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2)) ∧
      (∀n:ℕ,Scales.eta q L n<ηcmp) ∧
      (∀k n N:ℕ,k<n→∀T:ℝ,0≤T→
        T≤Csched*(∑j∈Finset.Icc n N,Scales.tau q L j*(1+Scales.ell q L j))→
        T/Scales.tau q L k<Tcmp) ∧
      (∀n:ℕ,J*(Scales.eta q L n)^2≤1/1024) ∧
      ∀ N:ℕ,∃ e:∀p:Parameters q L BRef N,
        LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (initial q L BRef p),
      (∀p,Theorem12EvolutionConclusions (e p)) ∧
      TagData e ∧ PartitionData e ∧ FactoryData e ∧ MomentData e ∧
      Continuous (fun z:Parameters q L BRef N × Icc (0:ℝ) 1=>normalizedCenters e z.1 z.2) ∧
      Continuous (fun z:Parameters q L BRef N × Icc (0:ℝ) 1=>unstable e z.1 z.2) ∧
      (∀p:Parameters q L BRef N,unstable e p 0=p.val) ∧
      QuietHierarchyInitialCarrier.PrefixData e δ ∧
      ∃pquiet:Parameters q L BRef N,
      (∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        |unstable e pquiet t n|≤BRef*Scales.ReferenceBox.width q L n) ∧
      (∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        let μ:=QuietHierarchyInitialCarrier.tag e pquiet n
        let μ0:=QuietHierarchyInitialCarrier.initialTag q L BRef pquiet n
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e pquiet).vorticity s))
        let Z:=TransportedCanonicalReference.reference 1 (e pquiet).vorticity
        let axes:=CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j t)))
        axes∈interior SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (centers μ) t<Scales.d q L n*(r/2) ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (fun _ s=>Z s+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2) ∧
      ∀n:Fin (N+1),
        let S:=1/Scales.tau q L n
        let μ:=QuietHierarchyInitialCarrier.tag e pquiet n
        let γ:=fun s=>CenteredChart.axesCLM (fun j=>center
          (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j (Scales.tau q L n*s))))
        let A:=fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
        let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
        let V:=fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
        let ξ:=fun s=>(γ s).2
        AbsolutelyContinuousOnInterval γ 0 S ∧ ContDiffOn ℝ 1 γ (Ioo 0 S) ∧
        ∃θ:ℝ→ℝ,AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc 0 S) ∧
          θ 0=0 ∧ ContDiffOn ℝ 1 θ (Ioo 0 S) ∧
          (∀s∈Icc (0:ℝ) S,
            (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (θ s+SourceCommonPhasePaths.relativePhase (γ s).1/2) ∧
            (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (θ s-SourceCommonPhasePaths.relativePhase (γ s).1/2)) ∧
          (∀s∈Icc (0:ℝ) S,γ s=FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
          (∀s∈Ioo (0:ℝ) S,HasDerivAt θ
            (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
              (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s) ∧
          AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
            AbsolutelyContinuousOnInterval V 0 S :=by
  dsimp only
  obtain ⟨η0,hη0,hη01,C,hC,hAll⟩:=HierarchyQuietSourceGraphParametersC1.exists_constants
    hq hCfr ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro ηcmp Tcmp Csched J hηcmp hTcmp hCsch hJ L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hEtaCmp,hClock,hCap,hFamilies⟩:=
    hAll ηcmp Tcmp Csched J hηcmp hTcmp hCsch hJ L0
  refine ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hEtaCmp,hClock,hCap,?_⟩
  intro N
  obtain ⟨e,hConclusion,hTag,hPartition,hFactory,hMoment,hCentersC,hUnstableC,hTrace,hPrefix,
    pquiet,hQuiet,hNonU⟩:=hFamilies N
  refine ⟨e,hConclusion,hTag,hPartition,hFactory,hMoment,hCentersC,hUnstableC,hTrace,hPrefix,
    pquiet,hQuiet,hNonU,?_⟩
  intro n
  exact phase_data hTag hPrefix hBox pquiet n
    (fun t ht=>interior_subset ((hNonU t ht n).1))

end EulerLean.Patch.HierarchyQuietSourcePhasesC1
