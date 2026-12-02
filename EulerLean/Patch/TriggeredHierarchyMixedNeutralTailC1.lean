import EulerLean.Patch.TriggeredHierarchyMixedNeutralEnvelopesC1
import EulerLean.Patch.TriggeredHierarchyInitialNeutralTailC1

/-!
# Actual neutral tails on the whole prolonged mixed prefix

Printed43--45,48. ONE actual mixed-envelope producer retains its entire
constants, original cofinal scale selection, family and final horizon.
Its SAME final-H lower/top carriers and current envelopes yield actual
signed finite-tail rows and true first/second spatial derivatives before
all three original-clock Gaussian estimates. No new stop, envelope,
field, moment law or derivative certificate is supplied. General active
stage coverage and proportional forcing remain separate.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyMixedNeutralTailC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredHierarchyMixedNonUContinuationC1
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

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
      (0<H→TriggeredHierarchyInitialNeutralEnvelopesC1.InitialEnvelopes q L K N μ H) ∧
      (0<H→TriggeredHierarchyInitialNeutralTailC1.NeutralTailData q L K δ N μ Ω H) :=by
  dsimp only
  classical
  obtain ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,hK0,hChoose⟩:=TriggeredHierarchyMixedNeutralEnvelopesC1.exists_constants
      hq hCfr ε δ hε hδ hδmax hrn hap hapmax hrnmax degrees
  refine ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,hK0,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hSource⟩:=hChoose K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro a ha u hu hA hV hU hC hR hDir Lbase
  obtain ⟨L,hLLbase,hNum,hFamily⟩:=hSource a ha u hu hA hV hU hC hR hDir Lbase
  refine ⟨L,hLLbase,hNum,?_⟩
  intro N hq0 p e he ψ H hH hH1 hSafe
  obtain ⟨hContinuation,hFinal,hEnvelope⟩:=hFamily p he ψ H hH hH1 hSafe
  refine ⟨hContinuation,hFinal,hEnvelope,?_⟩
  intro hHpos
  obtain ⟨hLower,_,_,_,hTopStrict⟩:=hFinal hHpos
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L _ p (u 0) ψ
  have hL:Real.log 8≤L:=hNum.1
  have hMacro:∀t∈Icc (0:ℝ) H,∀j≤N,∀i:Fin 4,
      ∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ j i t x=0:=by
    intro t ht j hj i
    have hSmall:3*δ*Scales.R L j/4≤δ*Scales.R L j:=by
      have hp:=mul_pos hδ (Scales.R_pos L j)
      linarith only [hp]
    have hCar:∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L j:Plane))
          (3*δ*Scales.R L j/4)→μ j i t x=0:=by
      by_cases hjN:j<N
      · have hh:=hLower j hjN
        dsimp only [TriggeredHierarchyLowerImprovementOnPrefixC1.ImprovementData] at hh
        obtain ⟨_,_,_,_,_,_,_,_,hPhysical⟩:=hh
        exact ((hPhysical t ht).2.2 i).2.2.1
      · have hjN':j=N:=Nat.le_antisymm hj (Nat.le_of_not_gt hjN)
        subst j
        exact (hTopStrict t ht).2.1 i
    exact hCar.mono (fun x hx hout=>hx (fun hin=>hout (Metric.closedBall_subset_closedBall hSmall hin)))
  obtain ⟨hflow,_,_,_,_,htr,hInitial,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  obtain ⟨hCB,hCI,hB,hI⟩:=hEnvelope hHpos
  dsimp only [TriggeredHierarchyInitialNeutralTailC1.NeutralTailData]
  intro t ht n k hkn x hx
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hH1⟩
  have hActual:=HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ.le hδmax hkn hflow μ μ₀
    (fun j hj i=>htr j i) (fun j hj i=>(hInitial j hj i).1)
    (fun j hj i=>(hInitial j hj i).2.1) (fun j hj i=>(hInitial j hj i).2.2.1)
    (fun j hj i=>(hInitial j hj i).2.2.2.1) t ht1
    (TransportedCanonicalReference.reference 1 Ω t) x (hMacro t ht) hx
  let CB:=14*K+64
  let CI:=256*Real.exp 64*CB
  let b:=fun j i=>center (μ j i t)
  let c:=fun j=>SourceRigidResidual.mean (b j)
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫y:Plane,ω j y •y
  let Bcost:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let J:=Finset.Ico (n+1) (N+1)
  have hIW:=Scales.HierarchyNeutralTailWeights.impulse_bound hq hL hCI ht.1 n N (fun j=>‖I j‖)
    (fun j hj=>by
      have hp:1≤j:=(Nat.succ_le_succ (Nat.zero_le n)).trans (Finset.mem_Ico.mp hj).1
      have hjN:j≤N:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      exact (hI j hp hjN).2.2 t ht)
  have hBW:=Scales.HierarchyNeutralTailWeights.cost_bound hq hL hCB ht.1 n N Bcost
    (fun j hj=>(hB t ht j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2.2)
  obtain ⟨hSpatial,_,_,hV,hD,hH⟩:=hActual
  obtain ⟨hRows,hTail,_,hEq,hK,hG,hO,hGEq,hOEq,hFD,hHD,_,_⟩:=hSpatial
  rw [←hGEq] at hFD
  rw [←hOEq] at hHD
  refine ⟨hRows,hTail,hEq,hK,hG,hO,hFD,hHD,hIW,hBW,?_,?_,?_⟩
  · calc
      _≤4*(2*CI*Scales.epsilon q L n*(t/Scales.tau q L n+(t/Scales.tau q L n)^2))+
          16*(2*CB*Scales.epsilon q L n*(1+t/Scales.tau q L n)):=
        hV.trans (by simpa only [CB,CI,I,Bcost,b,c,ω,J,SourceRigidResidual.mean,mul_assoc] using
          (add_le_add (mul_le_mul_of_nonneg_left hIW (by norm_num:0≤(4:ℝ)))
            (mul_le_mul_of_nonneg_left hBW (by norm_num:0≤(16:ℝ)))))
      _=_:=by ring
  · calc
      _≤16*(2*CI*Scales.epsilon q L n*(t/Scales.tau q L n+(t/Scales.tau q L n)^2))+
          96*(2*CB*Scales.epsilon q L n*(1+t/Scales.tau q L n)):=
        hD.trans (by simpa only [CB,CI,I,Bcost,b,c,ω,J,SourceRigidResidual.mean,mul_assoc] using
          (add_le_add (mul_le_mul_of_nonneg_left hIW (by norm_num:0≤(16:ℝ)))
            (mul_le_mul_of_nonneg_left hBW (by norm_num:0≤(96:ℝ)))))
      _=_:=by ring
  · calc
      _≤96*(2*CI*Scales.epsilon q L n*(t/Scales.tau q L n+(t/Scales.tau q L n)^2))+
          768*(2*CB*Scales.epsilon q L n*(1+t/Scales.tau q L n)):=
        hH.trans (by simpa only [CB,CI,I,Bcost,b,c,ω,J,SourceRigidResidual.mean,mul_assoc] using
          (add_le_add (mul_le_mul_of_nonneg_left hIW (by norm_num:0≤(96:ℝ)))
            (mul_le_mul_of_nonneg_left hBW (by norm_num:0≤(768:ℝ)))))
      _=_:=by ring


end EulerLean.Patch.TriggeredHierarchyMixedNeutralTailC1
