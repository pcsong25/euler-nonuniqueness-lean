import EulerLean.Patch.TriggeredHierarchyInitialNeutralEnvelopesC1
import EulerLean.Patch.HierarchyUpperNeutralNormalizedC1
import EulerLean.Scales.HierarchyNeutralTailWeights

/-!
# Actual initial-prefix neutral-tail estimates in the original physical clock

Printed45 and48, the three orders of (5.14), on a genuine initial prefix.
ONE envelope factory retains its original comparison T and its original
Sshort. A further SAME-history macro prefix restricts ONLY the appended
actual tail conclusion. All signed donors, their previous radii, original
cutoff and physical impulse envelopes precede the scalar Gaussian bounds.
No future stage coverage, current-zero impulse or relative envelope enters.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialNeutralTailC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- Actual OUTPUT only; all fields and moments are the literal signed finite tail. -/
def NeutralTailData (q L K δ:ℝ) (N:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (Ω:ℝ→Plane→ℝ) (S:ℝ):Prop:=
  let CB:=14*K+64
  let CI:=256*Real.exp 64*CB
  ∀t∈Icc (0:ℝ) S,∀n k:ℕ,k≤n→∀x:Plane,
    x∈Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L k:Plane))
      (2*δ*Scales.R L k)→
    let b:=fun j i=>center (μ j i t)
    let c:=fun j=>SourceRigidResidual.mean (b j)
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫y:Plane,ω j y •y
    let Bcost:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let ωtail:=fun y:Plane=>∑j∈J,ω j y
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    let s:=t/Scales.tau q L n
    (∀j∈J,Integrable (ω j) volume ∧ Integrable (fun y:Plane=>ω j y •y) volume ∧
      Integrable (fun y:Plane=>ω j y •kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>ω j y •gradient (x-y)) volume ∧
      Integrable (fun y:Plane=>ω j y •secondOperator (x-y)) volume ∧
      (∫y:Plane,ω j y)=0 ∧ I j=∑i:Fin 4,(Scales.Gamma q L j*strength i) •b j i) ∧
    Integrable ωtail volume ∧ canonicalVelocity ωtail=U ∧
    Integrable (fun y:Plane=>ωtail y •kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ωtail y •gradient (x-y)) volume ∧
    Integrable (fun y:Plane=>ωtail y •secondOperator (x-y)) volume ∧
    HasFDerivAt U (∫y:Plane,ωtail y •gradient (x-y)) x ∧
    HasFDerivAt (fderiv ℝ U) (∫y:Plane,ωtail y •secondOperator (x-y)) x ∧
    (Scales.tau q L n/(Scales.R L n)^3)*(∑j∈J,‖I j‖)≤
      2*CI*Scales.epsilon q L n*(s+s^2) ∧
    (Scales.tau q L n/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*Bcost j)≤
      2*CB*Scales.epsilon q L n*(1+s) ∧
    (Scales.tau q L n/Scales.R L n)*‖U x‖≤
      8*CI*Scales.epsilon q L n*(s+s^2)+32*CB*Scales.epsilon q L n*(1+s) ∧
    Scales.tau q L n*‖fderiv ℝ U x‖≤
      32*CI*Scales.epsilon q L n*(s+s^2)+192*CB*Scales.epsilon q L n*(1+s) ∧
    (Scales.tau q L n*Scales.R L n)*‖fderiv ℝ (fderiv ℝ U) x‖≤
      192*CI*Scales.epsilon q L n*(s+s^2)+1536*CB*Scales.epsilon q L n*(1+s)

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
        (TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ)) ∧
        ∃ Sshort:ℝ,0<Sshort ∧ Sshort≤T ∧
          TriggeredHierarchyInitialNeutralEnvelopesC1.InitialEnvelopes q L K N μ Sshort ∧
          ∃ S:ℝ,0<S ∧ S≤Sshort ∧ NeutralTailData q L K δ N μ Ω S :=by
  obtain ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    TriggeredHierarchyInitialNeutralEnvelopesC1.exists_constants hrn hap hapmax hrnmax
  refine ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hb hEta hCost hGrowth ha u hu hA hV hU hC hR0 hDir p hMargin e he ψ
  dsimp only
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  obtain ⟨T,hT,hT1,hS,hRefs,hFirstTop,hZeroTop,hComparison,Sshort,hShort,hShortT,hEnv⟩:=
    hGiven hq hL hScale hδ hδmax hSmall hb hEta hCost hGrowth ha u hu hA hV hU hC hR0 hDir p hMargin he ψ
  obtain ⟨M,hM,hBound,hTM,hTM1,_,hMacro⟩:=
    TriggeredHierarchyCommonMacroPrefixC1.common_prefix p (u 0) hq
      (Scales.L_pos_of_log_eight_le hL).le hδ hb hMargin he
  let TM:=QuietHierarchyInitialCarrier.prefixTime q L δ M N
  let S:=min Sshort TM
  have hSpos:0<S:=lt_min hShort hTM
  have hSshort:S≤Sshort:=min_le_left _ _
  have hSM:S≤TM:=min_le_right _ _
  refine ⟨T,hT,hT1,hS,hRefs,hFirstTop,hZeroTop,hComparison,
    Sshort,hShort,hShortT,hEnv,S,hSpos,hSshort,?_⟩
  obtain ⟨hflow,_,_,_,_,htr,hInitial,_⟩:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  obtain ⟨hCB,hCI,hB,hI⟩:=hEnv
  dsimp only [NeutralTailData]
  intro t ht n k hkn x hx
  have htShort:t∈Icc (0:ℝ) Sshort:=⟨ht.1,ht.2.trans hSshort⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,((ht.2.trans hSshort).trans hShortT).trans hT1⟩
  have hCarrier (j:ℕ) (hj:j≤N) (i:Fin 4):
      ∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ j i t y=0:=by
    have hc:∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L j:Plane))
          (3*δ*Scales.R L j/4)→μ j i t y=0:=by
      simpa only [μ,Ω,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hj] using
        (hMacro ψ t ⟨ht.1,ht.2.trans hSM⟩ ⟨j,Nat.lt_succ_of_le hj⟩ i).1
    filter_upwards [hc] with y hy hout
    apply hy
    exact fun hin=>hout (Metric.closedBall_subset_closedBall
      (by have hp:=mul_pos hδ (Scales.R_pos L j);linarith) hin)
  have hActual:=HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ.le hδmax hkn hflow μ μ₀
    (fun j hj i=>htr j i) (fun j hj i=>(hInitial j hj i).1)
    (fun j hj i=>(hInitial j hj i).2.1) (fun j hj i=>(hInitial j hj i).2.2.1)
    (fun j hj i=>(hInitial j hj i).2.2.2.1) t ht1
    (TransportedCanonicalReference.reference 1 Ω t) x hCarrier hx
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
      exact (hI j hp hjN).2.2 t htShort)
  have hBW:=Scales.HierarchyNeutralTailWeights.cost_bound hq hL hCB ht.1 n N Bcost
    (fun j hj=>(hB t htShort j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2.2)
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

end EulerLean.Patch.TriggeredHierarchyInitialNeutralTailC1
