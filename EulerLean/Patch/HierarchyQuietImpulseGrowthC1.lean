import EulerLean.Patch.HierarchyQuietSelectionC1
import EulerLean.Patch.HierarchySourceBoxImpulseGrowthC1
import EulerLean.Patch.HierarchySignedImpulseNormalizationC1
import EulerLean.Patch.HierarchySourceInitialImpulse
import EulerLean.Patch.QuietHierarchyFiniteTagDataC1

/-!
# Zero-initial impulse growth of the SAME selected quiet Euler family

Source printed43--44,68--69. ONE actual quiet selector retains its ENTIRE
constants, ONE L before ALL cutoffs, SAME family and SAME quiet parameter.
Actual first moments and exact raw-radius carrier equivalences turn its
proved quiet geometry into the ordinary original-time impulse estimate.
The existing original-disk theorem gives actual I(0)=0; the true density
moment identity gives the normalized midpoint-offset bound. No current
probability, stopped geometry, initial zero, rate/growth, selected family,
phase path, new L or desired coefficient certificate is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietImpulseGrowthC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

theorem exists_constants {q Cfr : ℝ} (hq : 3≤q)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ r : ℝ)
    (hε : 0<ε) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hr : 0<r) (hrmax : r≤1/32) (degrees : Finset ℕ) :
    ∃ η₀>0,η₀<1 ∧ ∃ C≥1,
    let Cvar:=2*C
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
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
      ∀n:ℕ,n+1≤N→
        let Γ:=Scales.Gamma q L (n+1)
        let d:=Scales.d q L (n+1)
        let μ:=QuietHierarchyInitialCarrier.tag e pquiet
        let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*ConfigurationField.strength i) (μ (n+1))
        let I:=TransportMoment.centroid ω
        let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
        let M1:=64*Scales.h L^Scales.beta q
        let F0:=52*H*Γ*d^2
        I 0=0 ∧ ∀t∈Icc (0:ℝ) 1,
          ‖I t‖≤(F0*t)*Real.exp (M1*t) ∧
          ‖(CenteredChart.axesCLM (fun i=>center
            (CanonicalSpatialRescaling.density d 1 (μ (n+1) i t)))).2‖≤
              (26*H*d*t)*Real.exp (M1*t) :=by
  dsimp only
  classical
  obtain ⟨η0,hη0,hη01,C,hC,hAll⟩:=HierarchyQuietSelectionC1.exists_constants
    hq hCfr ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro L0
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hActual⟩:=hAll L0
  refine ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,?_⟩
  intro N
  obtain ⟨e,hE,hTag,hPart,hFactory,hMoment,hCenters,hU,hTrace,hPrefix,pquiet,hQuiet,hData⟩:=hActual N
  refine ⟨e,hE,hTag,hPart,hFactory,hMoment,hCenters,hU,hTrace,hPrefix,pquiet,hQuiet,hData,?_⟩
  let B:=HierarchyQuietUnstableFacesC1.referenceConstant (2*C)
  let μ:=QuietHierarchyInitialCarrier.tag e pquiet
  let μ0:=QuietHierarchyInitialCarrier.initialTag q L B pquiet
  let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e pquiet).vorticity s))
  let Z:=TransportedCanonicalReference.reference 1 (e pquiet).vorticity
  let core:=fun k:Fin (N+1)=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ k))
  let macroRadius:=fun k:Fin (N+1)=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F
    (fun _ t=>Z t+(Scales.R L k:Plane))
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hInit,htr,hTags,_⟩:=
    QuietHierarchyFiniteTagDataC1.properties hTag hPrefix pquiet
  have hInitAE:(initial q L B pquiet)=ᵐ[volume]
      HierarchyVelocitySplitting.density q L N ConfigurationField.strength μ0:=
    Eventually.of_forall (fun x=>congrFun hInit x)
  have hRegular (k:Fin (N+1)):
      (∀t∈Icc (0:ℝ) 1,∀j,
        Integrable (fun x:Plane=>μ k j t x • x) volume ∧
        Integrable (fun x:Plane=>CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t) x • x) volume ∧
        center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t))=
          (Scales.d q L k)⁻¹ • center (μ k j t)) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,core k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ k j t)) R→μ k j t x=0) ∧
      (∀t∈Icc (0:ℝ) 1,∀R≥0,macroRadius k t≤R ↔
        ∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) R→μ k j t x=0):=by
    have hk:((k:ℕ)≤N):=Nat.le_of_lt_succ k.isLt
    have hh:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L k)
      hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
      (fun j=>(hTags k hk j).1) (fun j=>(hTags k hk j).2.1)
      (fun j=>(hTags k hk j).2.2.1) (fun j=>(hTags k hk j).2.2.2.1)
      (fun j=>(hTags k hk j).2.2.2.2.1) (fun j=>(hTags k hk j).2.2.2.2.2) (Scales.R L k:Plane)
    dsimp only at hh
    obtain ⟨_,_,_,_,hCI,hMI,_,_,hMom,_,_,_,_,_⟩:=hh
    exact ⟨hMom,hCI,hMI⟩
  have hMacro:∀t∈Icc (0:ℝ) 1,∀j≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0:=by
    intro t ht j hj i
    let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
    have hRaw:macroRadius k t<δ*Scales.R L j:=(hData t ht k).2.2.1
    exact (((hRegular k).2.2 t ht (δ*Scales.R L j)
      (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp hRaw.le) i
  intro n hnN
  let k:Fin (N+1):=⟨n+1,Nat.lt_succ_of_le hnN⟩
  let Γ:=Scales.Gamma q L (n+1)
  let d:=Scales.d q L (n+1)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*ConfigurationField.strength i) (μ (n+1))
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let M1:=64*Scales.h L^Scales.beta q
  let F0:=52*H*Γ*d^2
  have hd:0<d:=Scales.d_pos q L (n+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (n+1)
  have hCore:∀t∈Icc (0:ℝ) 1,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ (n+1) i t)) d→μ (n+1) i t x=0:=by
    intro t ht i
    have hRaw:core k t<d*(r/2):=(hData t ht k).2.1
    have hSmall:d*(r/2)≤d:=by
      have hr1:r/2≤1:=by linarith only [hrmax]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 hd.le
    exact (((hRegular k).2.1 t ht d hd.le).mp (hRaw.le.trans hSmall)) i
  have hChart:∀t∈Icc (0:ℝ) 1,∃p:FullChartSmooth.Parameters,
      p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center
        (CanonicalSpatialRescaling.density d 1 (μ (n+1) i t)))=FullChartSmooth.inverseTuple p:=by
    intro t ht
    change (CenteredChart.axesCLM (fun i=>center
      (CanonicalSpatialRescaling.density d 1 (μ (n+1) i t))))∈SourceQuietChartClosure.sourceBox
    exact interior_subset ((hData t ht k).1)
  obtain ⟨_,_,_,_,_,_,_,_,hGrowth⟩:=HierarchySourceBoxImpulseGrowthC1.bound zero_lt_one hq hL8 hL2
    hδ hδmax hnN hflow hΩtr hΩ1 hΩTop μ μ0 (fun j _ i=>htr j i) hInitAE
    (fun j hj i=>(hTags j hj i).1) (fun j hj i=>(hTags j hj i).2.1)
    (fun j hj i=>(hTags j hj i).2.2.1) (fun j hj i=>(hTags j hj i).2.2.2.1)
    (fun i=>(hTags (n+1) hnN i).2.2.2.2.1) (fun i=>(hTags (n+1) hnN i).2.2.2.2.2)
    Z hMacro hCore hChart
  have hI0:I 0=0:=by
    have hz:=HierarchySourceInitialImpulse.quiet hTag pquiet k
    have hTagEq:μ (n+1)=(fun j=>FiniteDiskEulerContinuity.tag (e pquiet)
        (Scales.a q L (n+1)) (QuietHierarchyEulerParameterFamily.centers q L B pquiet (k,j))):=by
      funext j
      simp only [μ,QuietHierarchyInitialCarrier.tag,dif_pos hnN,k,B]
    change (∫x:Plane,ClusterEnergy.vorticity (fun i=>Γ*ConfigurationField.strength i)
      (fun i=>μ (n+1) i 0) x • x)=0
    rw [hTagEq]
    simpa only [radii] using hz.2.2
  refine ⟨hI0,?_⟩
  intro t ht
  have hPhysical:‖I t‖≤(F0*t)*Real.exp (M1*t):=by
    have hh:=hGrowth t ht
    change ‖I t‖≤(‖I 0‖+F0*t)*Real.exp (M1*t) at hh
    simpa only [hI0,norm_zero,zero_add] using hh
  refine ⟨hPhysical,?_⟩
  have hNorm:=HierarchySignedImpulseNormalizationC1.at_time zero_lt_one hnN
    hflow hΩtr hΩ1 hΩTop μ μ0 (fun j _ i=>htr j i) hInitAE
    (fun j hj i=>(hTags j hj i).1) (fun j hj i=>(hTags j hj i).2.1)
    (fun i=>(hTags (n+1) hnN i).2.2.2.2.1) (fun i=>(hTags (n+1) hnN i).2.2.2.2.2) t ht
  rw [hNorm.2.2.2.2.2]
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hΓ) hd)).mpr
  exact hPhysical.trans_eq (by dsimp only [F0];ring)

end EulerLean.Patch.HierarchyQuietImpulseGrowthC1
