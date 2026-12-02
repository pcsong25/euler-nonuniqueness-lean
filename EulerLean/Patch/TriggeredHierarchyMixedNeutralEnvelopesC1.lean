import EulerLean.Patch.TriggeredHierarchyMixedNonUContinuationC1
import EulerLean.Patch.TriggeredHierarchyInitialNeutralEnvelopesC1
import EulerLean.Patch.TriggeredHierarchySourceBoxImpulseGrowthC1
import EulerLean.Patch.TriggeredHierarchySourceBoxGroupedCostC1

/-!
# Actual neutral envelopes on the prolonged mixed prefix

Printed43--44,48,69. ONE mixed continuation retains its full constants,
scale choice, original family and every conclusion. Its SAME final-H
analytic output supplies actual all-donor grouped costs and physical-zero
impulse growth on the whole requested interval, without a shorter-prefix
choice or desired envelope input. Only the original lower-U safe premise
remains; general later activation and multi-outgoing coverage are separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyMixedNeutralEnvelopesC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic Vortex ConfigurationField
open SourceNormalizationJetsC1 HierarchyOutgoingPairImpulseGrowthC1
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredHierarchyMixedNonUContinuationC1
open scoped ENNReal Topology

private theorem polynomial_bound {P X Y F A B K:ℝ}
    (hP:0≤P) (hX:0≤X) (hY:0≤Y) (hF:0≤F) (hFmax:F≤Real.exp 64)
    (hCB:0≤14*K+64) (hA:A≤14*K+64) (hB:B≤14*K+64) :
    (256*P*(A*X+B*Y))*F≤(256*Real.exp 64*(14*K+64))*P*(X+Y):=by
  have hInside:A*X+B*Y≤(14*K+64)*(X+Y):=by
    exact (add_le_add (mul_le_mul_of_nonneg_right hA hX)
      (mul_le_mul_of_nonneg_right hB hY)).trans_eq (mul_add _ _ _).symm
  calc
    _≤(256*P*((14*K+64)*(X+Y)))*F:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hInside (mul_nonneg (by norm_num) hP)) hF
    _≤(256*P*((14*K+64)*(X+Y)))*Real.exp 64:=mul_le_mul_of_nonneg_left hFmax
      (mul_nonneg (mul_nonneg (by norm_num) hP) (mul_nonneg hCB (add_nonneg hX hY)))
    _=_:=by ac_rfl

theorem exists_constants {q Cfr rn ap:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (ε δ:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64) (degrees:Finset ℕ):
    let C0:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda
    ∃ηQ>0,ηQ<1 ∧ ∃CQ≥1,
    let Cvar:=2*CQ
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K0:ℝ,16≤K0 ∧ ∀K:ℝ,K0≤K→∃Cstar≥1,
      ∀a:ℝ,a<0→∀u:ℝ→VortexState,
      (∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)→
      Intrinsic.A (u 0).1 (u 0).2=1→ActualSaddle.V (u 0).1 (u 0).2=0→
      0<ActualSaddle.U (u 0).1 (u 0).2→0<Intrinsic.C (u 0).1 (u 0).2→
      Intrinsic.R (u 0).1 (u 0).2=8*K^2→OutgoingAsymptotics.outDirection u=1→
      ∀Lbase:ℝ,∃L:ℝ,Lbase≤L ∧
      NumericalData q L BRef ε δ rn ap ηQ ηPair δPair Cstar K Cvar (u 0) degrees ∧
      ∀{N:ℕ}{hq0:1<q},∀p:Parameters q L BRef N,
      ∀{e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L BRef p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ H:ℝ,0≤H→H≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L BRef p (u 0) ψ
      (∀t∈Icc (0:ℝ) H,∀k<N,
        |ContinuousUnstableObservable.value (CenteredChart.axesCLM
          (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))).1|
            ≤BRef*Scales.ReferenceBox.width q L k)→
      ContinuationData q L δ rn CQ ap Rpair K H N μ μ0 Ω ∧
      (0<H→FinalData q L δ rn CQ C0 ap Rpair Cpair Cstar K H N μ μ0 Ω u ψ) ∧
      (0<H→TriggeredHierarchyInitialNeutralEnvelopesC1.InitialEnvelopes q L K N μ H) :=by
  dsimp only
  classical
  obtain ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,hK0,hChoose⟩:=TriggeredHierarchyMixedNonUContinuationC1.exists_constants
      hq hCfr ε δ hε hδ hδmax hrn hap hapmax hrnmax degrees
  refine ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,hK0,?_⟩
  intro K hK
  have hK16:16≤K:=hK0.trans hK
  obtain ⟨Cstar,hCstar,hSource⟩:=hChoose K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro a ha u hu hA hV hU hC hR hDir Lbase
  obtain ⟨L,hLLbase,hNum,hFamily⟩:=hSource a ha u hu hA hV hU hC hR hDir Lbase
  refine ⟨L,hLLbase,hNum,?_⟩
  intro N hq0 p e he ψ H hH hH1 hSafe
  obtain ⟨hContinuation,hFinal⟩:=hFamily p he ψ H hH hH1 hSafe
  refine ⟨hContinuation,hFinal,?_⟩
  intro hHpos
  obtain ⟨hLower,hRefs,hInitialTop,hComparison,hTopStrict⟩:=hFinal hHpos
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let Ω:=(e ψ).vorticity
  let Z:=TransportedCanonicalReference.reference 1 Ω
  have hL:Real.log 8≤L:=hNum.1
  have hScale:Real.log 2≤3*Scales.alpha q*L:=hNum.2.1
  have hrn1:rn≤1:=by linarith only [hrnmax,hapmax]
  have hTime {t:ℝ} (ht:t∈Icc (0:ℝ) H):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hH1⟩
  have hLowerPhysical (j:ℕ) (hj:j<N):
      ∀t∈Icc (0:ℝ) H,∀i:Fin 4,
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ j i t)) (Scales.d q L j*rn)→μ j i t x=0) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L j:Plane))
          (3*δ*Scales.R L j/4)→μ j i t x=0):=by
    have hh:=hLower j hj
    dsimp only [TriggeredHierarchyLowerImprovementOnPrefixC1.ImprovementData] at hh
    obtain ⟨_,_,_,_,_,_,_,_,hPhysical⟩:=hh
    intro t ht i
    exact ⟨((hPhysical t ht).2.2 i).2.1,((hPhysical t ht).2.2 i).2.2.1⟩
  have hCore (j:ℕ) (hj:j<N):∀t∈Icc (0:ℝ) H,∀i:Fin 4,
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (μ j i t)) (Scales.d q L j)→μ j i t x=0:=by
    intro t ht i
    filter_upwards [(hLowerPhysical j hj t ht i).1] with x hx
    intro hout
    exact hx (fun hin=>hout (Metric.closedBall_subset_closedBall
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrn1 (Scales.d_pos q L j).le) hin))
  have hChart (j:ℕ) (hj:j<N):∀t∈Icc (0:ℝ) H,∃b:FullChartSmooth.Parameters,
      b.1∈smallSaddleBox ∧ ‖b.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L j) 1 (μ j i t)))=
        FullChartSmooth.inverseTuple b:=by
    intro t ht
    change CenteredChart.axesCLM (fun i=>center
      (CanonicalSpatialRescaling.density (Scales.d q L j) 1 (μ j i t)))∈SourceQuietChartClosure.sourceBox
    exact interior_subset (((hContinuation t ht).2.1 j hj).1)
  have hMacro:∀t∈Icc (0:ℝ) H,∀j≤N,∀i:Fin 4,
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t x=0:=by
    intro t ht j hj i
    have hSmall:3*δ*Scales.R L j/4≤δ*Scales.R L j:=by
      have hp:=mul_pos hδ (Scales.R_pos L j)
      linarith only [hp]
    have hCar:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L j:Plane))
        (3*δ*Scales.R L j/4)→μ j i t x=0:=by
      by_cases hjN:j<N
      · exact (hLowerPhysical j hjN t ht i).2
      · have hjN':j=N:=Nat.le_antisymm hj (Nat.le_of_not_gt hjN)
        subst j
        exact (hTopStrict t ht).2.1 i
    exact hCar.mono (fun x hx hout=>hx (fun hin=>hout (Metric.closedBall_subset_closedBall hSmall hin)))
  let CB:=14*K+64
  let CI:=256*Real.exp 64*CB
  let b:=fun j t i=>center (μ j i t)
  let c:=fun j t=>SourceRigidResidual.mean (b j t)
  let Bcost:=fun j t=>‖GeneralPairs.d₁ (b j t)‖*(‖GeneralPairs.m₁ (b j t)-c j t‖+‖GeneralPairs.d₁ (b j t)‖)+
    ‖GeneralPairs.d₂ (b j t)‖*(‖GeneralPairs.m₂ (b j t)-c j t‖+‖GeneralPairs.d₂ (b j t)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let I:=fun j=>TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity
    (fun i=>Scales.Gamma q L j*strength i) (μ j))
  have hCB:0≤CB:=by dsimp only [CB];linarith only [hK16]
  have hCI:0≤CI:=mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCB
  have h52:52≤CB:=by dsimp only [CB];linarith only [hK16]
  have h14:14≤CB:=by dsimp only [CB];linarith only [hK16]
  have h7:7≤CB:=by dsimp only [CB];linarith only [hK16]
  have hPairCoeff:14*K+12≤CB:=by dsimp only [CB];linarith
  have hβ:Scales.h L^Scales.beta q≤1:=by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    nlinarith only [mul_nonneg (Scales.L_pos_of_log_eight_le hL).le (Scales.beta_pos hq).le]
  have hExp (t:ℝ) (ht:t∈Icc (0:ℝ) H):Real.exp ((64*Scales.h L^Scales.beta q)*t)≤Real.exp 64:=by
    apply Real.exp_le_exp.mpr
    have ht1:t≤1:=ht.2.trans (hH1)
    have hh:Scales.h L^Scales.beta q*t≤1:=
      (mul_le_mul_of_nonneg_right hβ ht.1).trans (by simpa only [one_mul] using ht1)
    nlinarith only [hh]
  have hComp:=hComparison
  dsimp only [TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData] at hComp
  obtain ⟨P02,B02,P13,B13,_hP02,_hP13,_hAll,_hMd,_hMdS,_hMom,_hJets,_hEv,_hEm,
    _hNonneg,_hGrowth,_hGeometry,_hRate,hStage,hGrouped⟩:=hComp
  have hClock (t:ℝ):Scales.tau q L N*(t/Scales.tau q L N)=t:=by
    field_simp [(Scales.tau_pos q L N).ne']
  have hSigma (t:ℝ) (ht:t∈Icc (0:ℝ) H):t/Scales.tau q L N∈Icc (0:ℝ) (H/Scales.tau q L N):=
    ⟨div_nonneg ht.1 (Scales.tau_pos q L N).le,
      (div_le_div_iff_of_pos_right (Scales.tau_pos q L N)).mpr ht.2⟩
  have hB (t:ℝ) (ht:t∈Icc (0:ℝ) H) (j:ℕ) (hj:j≤N):
      (∀i,Integrable (fun x:Plane=>μ j i t x •x) volume ∧
        Integrable (fun x:Plane=>μ j i t x*‖x-b j t i‖^2) volume) ∧
      0≤Bcost j t ∧ Bcost j t≤CB*((Scales.d q L j)^2+Scales.Gamma q L j*t):=by
    have hΓt:0≤Scales.Gamma q L j*t:=mul_nonneg (Scales.Gamma_pos q L j).le ht.1
    have hNonneg (hVar:∀i:Fin 4,0≤variance (μ j i t)):0≤Bcost j t:=by
      exact add_nonneg (add_nonneg
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        (Finset.sum_nonneg fun i _=>hVar i)
    by_cases hjN:j<N
    · obtain ⟨hRows,_,_,_,_,hBound⟩:=TriggeredHierarchySourceBoxGroupedCostC1.at_time
        p (u 0) he ψ t (hTime ht) j hj (hCore j hjN t ht) (hChart j hjN t ht)
      refine ⟨fun i=>⟨(hRows i).1,(hRows i).2.2.2.1⟩,
        hNonneg (fun i=>(hRows i).2.2.2.2.1),?_⟩
      calc
        _≤52*(Scales.d q L j)^2:=hBound
        _≤CB*(Scales.d q L j)^2:=mul_le_mul_of_nonneg_right h52 (sq_nonneg _)
        _≤CB*((Scales.d q L j)^2+Scales.Gamma q L j*t):=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hΓt) hCB
    · have hjN':j=N:=Nat.le_antisymm hj (Nat.le_of_not_gt hjN)
      subst j
      have hg:=hGrouped (t/Scales.tau q L N) (hSigma t ht)
      dsimp only [HierarchyOutgoingPairGroupedCostC1.GroupedCostData] at hg
      simp only [time,zero_add,hClock] at hg
      obtain ⟨hRows,_,_,_,_,_,hBound⟩:=hg
      refine ⟨fun i=>⟨(hRows i).1,(hRows i).2.1⟩,
        hNonneg (fun i=>(hRows i).2.2.1),?_⟩
      calc
        _≤(14*K+12)*(Scales.d q L N)^2+14*Scales.Gamma q L N*t:=hBound
        _≤CB*(Scales.d q L N)^2+CB*(Scales.Gamma q L N*t):=add_le_add
          (mul_le_mul_of_nonneg_right hPairCoeff (sq_nonneg _))
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h14 hΓt)
        _=_:=by ring
  have hI (j:ℕ) (hj0:1≤j) (hj:j≤N):
      Integrable (fun x:Plane=>ClusterVarianceDynamics.clusterVorticity
        (fun i=>Scales.Gamma q L j*strength i) (μ j) 0 x •x) volume ∧ I j 0=0 ∧
      ∀t∈Icc (0:ℝ) H,‖I j t‖≤CI*Scales.h L^Scales.beta q*
        Scales.R L (j-1)^(Scales.nu q-3)*
        (Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2):=by
    let prev:=j-1
    have hjEq:j=prev+1:=(Nat.sub_add_cancel hj0).symm
    let P:=Scales.h L^Scales.beta q*Scales.R L prev^(Scales.nu q-3)
    have hP:0≤P:=mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      (Real.rpow_pos_of_pos (Scales.R_pos L prev) _).le
    have hΓ:0≤Scales.Gamma q L j:=(Scales.Gamma_pos q L j).le
    by_cases hjN:j<N
    · have hPrev:prev+1<N:=by simpa only [←hjEq] using hjN
      obtain ⟨hFirst,hZero,hBounds⟩:=TriggeredHierarchySourceBoxImpulseGrowthC1.bound
        hq hL hScale hδ hδmax hH hH1 p (u 0) he ψ (n:=prev) hPrev.le Z hMacro
          (by simpa only [←hjEq] using hCore j hjN)
          (by simpa only [←hjEq] using hChart j hjN)
      refine ⟨by simpa only [←hjEq] using hFirst,by simpa only [←hjEq] using hZero,?_⟩
      intro t ht
      have hh:=(hBounds t ht).2.2.1
      rw [←hjEq] at hh
      have hRaw:‖I j t‖≤(256*P*(52*(Scales.Gamma q L j*(Scales.d q L j)^2*t)+
          0*((Scales.Gamma q L j)^2*t^2)))*Real.exp ((64*Scales.h L^Scales.beta q)*t):=by
        exact hh.trans_eq (by dsimp only [P];ring)
      exact hRaw.trans (by
        simpa only [P,CI,CB,mul_assoc] using polynomial_bound hP
          (mul_nonneg (mul_nonneg hΓ (sq_nonneg _)) ht.1)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le (hExp t ht)
          hCB h52 (le_trans (by norm_num : (0:ℝ)≤14) h14))
    · have hjN':j=N:=Nat.le_antisymm hj (Nat.le_of_not_gt hjN)
      have hZeroN:I N 0=0:=by
        simpa only [I,μ,TransportMoment.centroid,ClusterVarianceDynamics.clusterVorticity] using hInitialTop.2
      refine ⟨by simpa only [hjN',μ,ClusterVarianceDynamics.clusterVorticity] using hInitialTop.1,
        (congrArg (fun jj=>I jj 0) hjN').trans hZeroN,?_⟩
      intro t ht
      have hh:=hStage prev (hjN'.symm.trans hjEq) (t/Scales.tau q L N) (hSigma t ht)
      dsimp only [StageGrowthData] at hh
      rw [←hjEq] at hh
      simp only [time,zero_add,hjN',hClock] at hh
      change ‖I N t‖≤(‖I N 0‖+_)*_ at hh
      rw [hZeroN,norm_zero,zero_add] at hh
      have hRaw:‖I j t‖≤(256*P*((14*K+12)*(Scales.Gamma q L j*(Scales.d q L j)^2*t)+
          7*((Scales.Gamma q L j)^2*t^2)))*Real.exp ((64*Scales.h L^Scales.beta q)*t):=by
        rw [hjN']
        exact hh.trans_eq (by dsimp only [P];ring)
      exact hRaw.trans (by
        simpa only [P,CI,CB,mul_assoc] using polynomial_bound hP
          (mul_nonneg (mul_nonneg hΓ (sq_nonneg _)) ht.1)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le (hExp t ht)
          hCB hPairCoeff h7)
  exact ⟨hCB,hCI,hB,hI⟩

end EulerLean.Patch.TriggeredHierarchyMixedNeutralEnvelopesC1
