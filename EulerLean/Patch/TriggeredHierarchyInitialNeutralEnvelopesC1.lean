import EulerLean.Patch.TriggeredHierarchyTopOutgoingPrefixC1
import EulerLean.Patch.TriggeredHierarchyInitialImpulsePrefixC1

/-!
# Actual all-donor impulse and grouped-cost envelopes on an initial prefix

Printed43--44,48,69. ONE actual top factory keeps its ENTIRE result at its
ORIGINAL T. ONE genuine lower initial prefix on the SAME history gives a
further minimum used ONLY for the appended actual all-donor envelopes.
Both neutral products, all variances, physical zero and native clocks stay
literal. No future stage coverage, cap or comparison at a new horizon is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialNeutralEnvelopesC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex ConfigurationField
open SourceNormalizationJetsC1 HierarchyOutgoingPairImpulseGrowthC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Actual conclusions only: the literal physical integrals and grouped cost. -/
def InitialEnvelopes (q L K:ℝ) (N:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (S:ℝ):Prop:=
  let CB:=14*K+64
  let CI:=256*Real.exp 64*CB
  let b:=fun j t i=>center (μ j i t)
  let c:=fun j t=>SourceRigidResidual.mean (b j t)
  let Bcost:=fun j t=>‖GeneralPairs.d₁ (b j t)‖*(‖GeneralPairs.m₁ (b j t)-c j t‖+‖GeneralPairs.d₁ (b j t)‖)+
    ‖GeneralPairs.d₂ (b j t)‖*(‖GeneralPairs.m₂ (b j t)-c j t‖+‖GeneralPairs.d₂ (b j t)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let I:=fun j=>TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity
    (fun i=>Scales.Gamma q L j*strength i) (μ j))
  0≤CB ∧ 0≤CI ∧
  (∀t∈Icc (0:ℝ) S,∀j≤N,
    (∀i,Integrable (fun x:Plane=>μ j i t x •x) volume ∧
      Integrable (fun x:Plane=>μ j i t x*‖x-b j t i‖^2) volume) ∧
    0≤Bcost j t ∧ Bcost j t≤CB*((Scales.d q L j)^2+Scales.Gamma q L j*t)) ∧
  ∀j:ℕ,1≤j→j≤N→
    Integrable (fun x:Plane=>ClusterVarianceDynamics.clusterVorticity
      (fun i=>Scales.Gamma q L j*strength i) (μ j) 0 x •x) volume ∧ I j 0=0 ∧
    ∀t∈Icc (0:ℝ) S,‖I j t‖≤CI*Scales.h L^Scales.beta q*
      Scales.R L (j-1)^(Scales.nu q-3)*
      (Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2)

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
        ∃ Sshort:ℝ,0<Sshort ∧ Sshort≤T ∧ InitialEnvelopes q L K N μ Sshort:=by
  obtain ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hFactory⟩:=
    TriggeredHierarchyTopOutgoingPrefixC1.exists_constants hrn hap hapmax hrnmax
  refine ⟨Rpair,hR,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hGiven⟩:=hFactory K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro q L B δ a N hq0 hq hL hScale hδ hδmax hSmall hb hEta hCost hGrowth ha u hu hA hV hU hC hR0 hDir p hMargin e he ψ
  dsimp only
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  obtain ⟨T,hT,hT1,hS,hRefs,hFirstTop,hZeroTop,hComparison⟩:=
    hGiven hq hL hScale hδ hδmax hSmall hb hEta hCost hGrowth ha u hu hA hV hU hC hR0 hDir p hMargin he ψ
  have hrn1:rn≤1:=by linarith only [hrnmax,hapmax]
  have hEtaLower (k:Fin (N+1)) (hk:(k:ℕ)<N):Scales.eta q L k<rn:=
    ((hEta k hk.le).trans hηPR).trans (hRrn.trans_le (by linarith only [hrn]))
  obtain ⟨Tl,hTl,hTl1,_hMacro,hLower,hILower⟩:=
    TriggeredHierarchyInitialImpulsePrefixC1.exists_prefix hq hL hScale hδ hδmax hrn hrn1 hCpair
      hb hEtaLower p (u 0) hMargin he ψ
  let Sshort:=min T Tl
  have hShort:0<Sshort:=lt_min hT hTl
  have hShortT:Sshort≤T:=min_le_left _ _
  have hShortL:Sshort≤Tl:=min_le_right _ _
  refine ⟨T,hT,hT1,hS,hRefs,hFirstTop,hZeroTop,hComparison,Sshort,hShort,hShortT,?_⟩
  let CB:=14*K+64
  let CI:=256*Real.exp 64*CB
  let b:=fun j t i=>center (μ j i t)
  let c:=fun j t=>SourceRigidResidual.mean (b j t)
  let Bcost:=fun j t=>‖GeneralPairs.d₁ (b j t)‖*(‖GeneralPairs.m₁ (b j t)-c j t‖+‖GeneralPairs.d₁ (b j t)‖)+
    ‖GeneralPairs.d₂ (b j t)‖*(‖GeneralPairs.m₂ (b j t)-c j t‖+‖GeneralPairs.d₂ (b j t)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let I:=fun j=>TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity
    (fun i=>Scales.Gamma q L j*strength i) (μ j))
  have hCB:0≤CB:=by dsimp only [CB];linarith only [hK]
  have hCI:0≤CI:=mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCB
  have h52:52≤CB:=by dsimp only [CB];linarith only [hK]
  have h14:14≤CB:=by dsimp only [CB];linarith only [hK]
  have h7:7≤CB:=by dsimp only [CB];linarith only [hK]
  have hPairCoeff:14*K+12≤CB:=by dsimp only [CB];linarith
  have hβ:Scales.h L^Scales.beta q≤1:=by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    nlinarith only [mul_nonneg (Scales.L_pos_of_log_eight_le hL).le (Scales.beta_pos hq).le]
  have hExp (t:ℝ) (ht:t∈Icc (0:ℝ) Sshort):Real.exp ((64*Scales.h L^Scales.beta q)*t)≤Real.exp 64:=by
    apply Real.exp_le_exp.mpr
    have ht1:t≤1:=ht.2.trans (hShortT.trans hT1)
    have hh:Scales.h L^Scales.beta q*t≤1:=
      (mul_le_mul_of_nonneg_right hβ ht.1).trans (by simpa only [one_mul] using ht1)
    nlinarith only [hh]
  have hComp:=hComparison
  dsimp only [TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData] at hComp
  obtain ⟨P02,B02,P13,B13,_hP02,_hP13,_hAll,_hMd,_hMdS,_hMom,_hJets,_hEv,_hEm,
    _hNonneg,_hGrowth,_hGeometry,_hRate,hStage,hGrouped⟩:=hComp
  have hClock (t:ℝ):Scales.tau q L N*(t/Scales.tau q L N)=t:=by
    field_simp [(Scales.tau_pos q L N).ne']
  have hSigma (t:ℝ) (ht:t∈Icc (0:ℝ) Sshort):t/Scales.tau q L N∈Icc (0:ℝ) (T/Scales.tau q L N):=
    ⟨div_nonneg ht.1 (Scales.tau_pos q L N).le,
      (div_le_div_iff_of_pos_right (Scales.tau_pos q L N)).mpr (ht.2.trans hShortT)⟩
  have hB (t:ℝ) (ht:t∈Icc (0:ℝ) Sshort) (j:ℕ) (hj:j≤N):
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
    · obtain ⟨_,_,_,_,_,_,hRows,hBound⟩:=hLower t ⟨ht.1,ht.2.trans hShortL⟩ j hjN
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
      ∀t∈Icc (0:ℝ) Sshort,‖I j t‖≤CI*Scales.h L^Scales.beta q*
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
      obtain ⟨hFirst,hZero,hBounds⟩:=hILower prev hPrev
      refine ⟨by simpa only [←hjEq] using hFirst,by simpa only [←hjEq] using hZero,?_⟩
      intro t ht
      have hh:=(hBounds t ⟨ht.1,ht.2.trans hShortL⟩).2.2.1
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
        simpa only [I,μ,TransportMoment.centroid,ClusterVarianceDynamics.clusterVorticity] using hZeroTop
      refine ⟨by simpa only [hjN',μ,ClusterVarianceDynamics.clusterVorticity] using hFirstTop,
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

end EulerLean.Patch.TriggeredHierarchyInitialNeutralEnvelopesC1
