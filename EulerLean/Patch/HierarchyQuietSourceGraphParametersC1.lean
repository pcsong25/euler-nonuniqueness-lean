import EulerLean.Patch.HierarchyQuietSourceParametersC1

/-!
# ONE actual quiet hierarchy scale after the source graph cap is fixed

Source PDF23,26--27,47--48,68--69. The actual quiet concentration constant
is fixed FIRST, followed by Cvar/BRef. Every later technical eta/time
threshold, schedule coefficient and nonnegative source graph constant J
then precedes ONE L, which precedes every finite cutoff N and its SAME
selected Euler family, tags and quiet datum. ALL existing margins and
original physical-clock schedule conclusions are retained literally.

The existing actual parameter producer is called ONCE with eta tolerance
min(etaCmp,1/[32*(J+1)]). Thus both eta_n and J*eta_n are at most1/32,
BEFORE their product proves J*eta_n^2<=1/1024 for ALL n. This discharges
the actual physical-profile consumer's numerical guard after the genuine
source Lemma3.4 constants are chosen. No graph-cap oracle, new Gaussian
estimate, per-N scale, phase change, schedule law or relative forcing
closure is assumed. The SAME original selected histories are preserved.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSourceGraphParametersC1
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
      ∀t∈Icc (0:ℝ) 1,∀n:Fin (N+1),
        let μ:=QuietHierarchyInitialCarrier.tag e pquiet n
        let μ0:=QuietHierarchyInitialCarrier.initialTag q L BRef pquiet n
        let F:=IntervalContinuousFlow.forward 1 (fun s=>canonicalVelocity ((e pquiet).vorticity s))
        let Z:=TransportedCanonicalReference.reference 1 (e pquiet).vorticity
        let axes:=CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ j t)))
        axes∈interior SourceQuietChartClosure.sourceBox ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (centers μ) t<Scales.d q L n*(r/2) ∧
        SourceSupportRadiusContinuity.rawRadius μ0 F (fun _ s=>Z s+(Scales.R L n:Plane)) t<δ*Scales.R L n ∧
        (∑j:Fin 4,variance (μ j t))<8*C*(Scales.a q L n)^2 :=by
  dsimp only
  obtain ⟨η0,hη0,hη01,C,hC,hAll⟩:=HierarchyQuietSourceParametersC1.exists_constants
    hq hCfr ε δ r hε hδ hδmax hr hrmax degrees
  refine ⟨η0,hη0,hη01,C,hC,?_⟩
  intro ηcmp Tcmp Csched J hηcmp hTcmp hCsch hJ L0
  have hTarget : 0<min ηcmp (1/(32*(J+1))) := lt_min hηcmp (by positivity)
  obtain ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,hEtaCmp,hClock,hFamilies⟩:=
    hAll (min ηcmp (1/(32*(J+1)))) Tcmp Csched hTarget hTcmp hCsch L0
  have hCap (n:ℕ) : J*(Scales.eta q L n)^2≤1/1024 := by
    have hη : 0≤Scales.eta q L n := (hEta n).1.le
    have hSmall : Scales.eta q L n≤1/(32*(J+1)) :=
      (hEtaCmp n).le.trans (min_le_right _ _)
    have hProd : Scales.eta q L n*(32*(J+1))≤1 :=
      (le_div_iff₀ (by positivity : (0:ℝ)<32*(J+1))).mp hSmall
    have hη32 : Scales.eta q L n≤1/32 := by
      nlinarith only [hProd,mul_nonneg hJ hη]
    have hJη32 : J*Scales.eta q L n≤1/32 := by
      nlinarith only [hProd,hη]
    calc
      _=(J*Scales.eta q L n)*Scales.eta q L n := by ring
      _≤(1/32:ℝ)*(1/32) := mul_le_mul hJη32 hη32 hη (by norm_num)
      _=1/1024 := by norm_num
  exact ⟨L,hLower,hL8,hL2,hEta,hHalf,hMargin,hMargins,hVarianceMargin,hDistance,hTimeMargin,
    hBox,hStatic,hMacroAll,(fun n=>(hEtaCmp n).trans_le (min_le_left _ _)),hClock,hCap,hFamilies⟩

end EulerLean.Patch.HierarchyQuietSourceGraphParametersC1
