import EulerLean.Scales.DeepNeutralTail
import EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1
import EulerLean.Patch.TriggeredHierarchyMixedNeutralEnvelopesC1

/-! Printed pp. 43–45. The quiet history pays for its entire own upper
field. On the triggered history the tail starts strictly after the
adjacent donor. Both estimates use the receiver clock and the original
physical time in the impulse. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PhysicalNeutralGradientTails
open Set MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic Scales
open HierarchyQuietSelectedNeutralUpperC1 TriggeredHierarchyMixedNonUContinuationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

private theorem pay {ε I B A P D H : ℝ} (hε : 0 < ε)
    (hI : I ≤ 2*ε*A) (hB : B ≤ 2*ε*P)
    (hD : D ≤ 16*I+96*B) (hH : H ≤ 96*I+768*B) :
    D/ε ≤ 32*A+192*P ∧ H/ε ≤ 192*A+1536*P := by
  constructor <;> apply (div_le_iff₀ hε).mpr
  · nlinarith only [hI,hB,hD]
  · nlinarith only [hI,hB,hH]

/-- Both spatial jets of the full quiet upper field, evaluated on
the observing ball about the actual unsigned mean. -/
def QuietEstimate (q L t : ℝ) (N n : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
    let d := d q L n
    let τ := tau q L n
    let Rn := R L n
    let ε := epsilon q L n
    let r := tau q L (n+1)/τ
    let s := t/τ
    let A := impulseConstant*(positionRatio q L n)^2*(r*s+s^2)
    let P := costConstant*r
    let c := SourceRigidResidual.mean (fun i => center (μ n i t))
    let U := HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    ∀ x ∈ Metric.closedBall c (2*d), ContDiffAt ℝ 2 U x ∧
      HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖/ε ≤ 32*A+192*P ∧
      (τ*Rn)*‖fderiv ℝ (fderiv ℝ U) x‖/ε ≤ 192*A+1536*P

/-- The actual quiet selector supplies NeutralData and UpperData together.
The lack of pair growth on this history saves the full additive age in
the grouped-cost term. The full-age impulse remains at every time. -/
theorem quiet {q L δ Cupper Cproj : ℝ} {N : ℕ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (hN : NeutralData q L N μ)
    (hU : UpperData q L δ Cupper Cproj N μ) {n : ℕ} (hn : n ≤ N) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    QuietEstimate q L t N n μ := by
  dsimp only [QuietEstimate]
  intro x hx
  obtain ⟨hc,hd,hh,hD,hH⟩ := (hU n hn t ht).2.2.1 x hx
  refine ⟨hc,hd,hh,?_⟩
  have hCI : 0 ≤ impulseConstant := by dsimp [impulseConstant]; positivity
  have hCB : 0 ≤ costConstant := by norm_num [costConstant]
  have hI (j : ℕ) (hj : j ∈ Finset.Ico (n+1) (N+1)) :=
    ((hN j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2 t ht).2.2.2
      (Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.lt_succ_self n) (Finset.mem_Ico.mp hj).1))
  have hB (j : ℕ) (hj : j ∈ Finset.Ico (n+1) (N+1)) :=
    ((hN j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2 t ht).2.2.1
  obtain ⟨hi,hb⟩ := DeepNeutralTail.weights hq hL hCI hCB ht.1 (le_refl (0:ℝ)) n n N
    (fun j => ‖impulse q L μ j t‖) (fun j => groupedCost μ j t) hI
    (fun j hj => by simpa only [mul_zero,add_zero] using hB j hj)
  simp only [div_self (Gamma_pos q L (n+1)).ne',one_pow,
    div_self (Real.rpow_pos_of_pos (R_pos L n) (nu q-3)).ne',mul_one,zero_div,add_zero] at hi hb
  apply pay (epsilon_pos (L_pos_of_log_eight_le hL) q n)
  · exact hi.trans_eq (by ring)
  · exact hb.trans_eq (by ring)
  · simpa only [mul_assoc] using hD
  · simpa only [mul_assoc] using hH

/-- At a single chosen scale for all cutoffs, the selected quiet parameter
has the sharpened whole-interval estimate. Its triggered partner uses the
same lower translated disks and the same fixed outgoing orbit. -/
theorem quiet_family {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    let hq₁ := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq
    ∃ B : ℝ, ∃ C ≥ 1, ∃ K ≥ 16, ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∀ Lrequest : ℝ, ∃ L ≥ max Lbase Lrequest, Real.log 8 ≤ L ∧
      ∀ N : ℕ, ∃ eQ : ∀ p : Parameters q L B N,
        LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p),
      ∃ pq : Parameters q L B N, HierarchyQuietSelectedTriggeredInitializationC1.QuietData
        q L B δ rn C N (hq0:=hq₁) eQ pq ∧
      ∃ eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B pq (u 0) ψ),
        TriggeredHierarchyEulerParameterFamily.TagData (hq:=hq₁) pq (u 0) eT ∧
        HierarchyQuietSelectedTriggeredInitializationC1.LowerMatchingData q L B N pq u (hq0:=hq₁) eQ eT ∧
        ∀ n ≤ N, ∀ t ∈ Icc (0:ℝ) 1,
          QuietEstimate q L t N n (QuietHierarchyInitialCarrier.tag (hq:=hq₁) eQ pq) := by
  dsimp only
  obtain ⟨Cupper,_,Cproj,_,Cs,_,Cq,_,Cl,_,Cr,_,Cph,_,sE,_,η,_,_,CQ,hCQ,_,
    Rp,_,_,_,δp,_,_,ηp,_,_,_,Cp,_,K,hK,a,ha,u,C₀,hC₀,hSource,Cstar,_,
    Ltop,hBase,_,_,Cx,_,Cf,_,hChoose⟩ :=
    HierarchyQuietSelectedNeutralUpperC1.exists_constants hq hCfr hStar0 hc hcmax ε hε hδ hδmax
      hrn hap hapmax hrnmax degrees Lbase
  refine ⟨HierarchyQuietUnstableFacesC1.referenceConstant (2*CQ),CQ,hCQ,K,hK,a,ha,u,C₀,hC₀,hSource,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNum,_,_,_,_,_,_,hFam⟩ := hChoose Lrequest
  refine ⟨L,(max_le_max_right _ hBase).trans hL,hNum.1,?_⟩
  intro N
  obtain ⟨eQ,pq,hQuiet,eT,hTop,hMatch,_,_,_,_,_,_,_,_,_,hN,hU⟩ := hFam N
  exact ⟨eQ,pq,hQuiet,eT,hTop.2.1,hMatch,fun n hn t ht => quiet hq hNum.1 hN hU hn ht⟩

/-- The actual deep physical jets and their receiver-scale bounds. -/
def DeepEstimate (q L CI CB t : ℝ) (N n : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (x : Plane) : Prop :=
    let τ := tau q L n
    let Rn := R L n
    let ε := epsilon q L n
    let r := tau q L (n+2)/τ
    let s := t/τ
    let G := radialRatio L (n+1)^(2*nu q)
    let H := radialRatio L n^(nu q-3)*G
    let A := CI*(positionRatio q L n)^2*H*(r*s+s^2)
    let P := CB*G*(r+s)
    let U := HierarchyNormalizedRemoteSplit.upper q L N (n+1) strength μ t
    HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖/ε ≤ 32*A+192*P ∧
      (τ*Rn)*‖fderiv ℝ (fderiv ℝ U) x‖/ε ≤ 192*A+1536*P

/-- The two successive geometric factors for the entire physical tail
strictly above the adjacent donor. The moment and grouped cost are the
integrals of the very same transported tags as the field. -/
theorem deep {T q L δ CI CB t : ℝ} {N n : ℕ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hCI : 0 ≤ CI) (hCB : 0 ≤ CB)
    {Ω : ℝ → Plane → ℝ} {F Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun v => canonicalVelocity (Ω v)) F Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ i, Flow.ExactTransportOn T (μ j i) (μ₀ j i) F)
    (h1 : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume)
    (hTop : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y)
    (hmass : ∀ j ≤ N, ∀ i, (∫ y : Plane, μ₀ j i y) = 1)
    (ht : t ∈ Icc (0:ℝ) T) (Z x : Plane)
    (hcarrier : ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(R L j:Plane)) (δ*R L j) → μ j i t y = 0)
    (hx : x ∈ Metric.closedBall (Z+(R L n:Plane)) (2*δ*R L n))
    (hi : ∀ j ∈ Finset.Ico (n+2) (N+1), ‖impulse q L μ j t‖ ≤
      CI*h L^beta q*R L (j-1)^(nu q-3)*(Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2))
    (hb : ∀ j ∈ Finset.Ico (n+2) (N+1), groupedCost μ j t ≤ CB*((d q L j)^2+Gamma q L j*t)) :
    DeepEstimate q L CI CB t N n μ x := by
  dsimp only [DeepEstimate]
  let U := HierarchyNormalizedRemoteSplit.upper q L N (n+1) strength μ t
  have hField := HierarchyUpperNeutralSpatialC1.bounds (q:=q) (n:=n+1) hL hδ hδmax
    (Nat.le_succ n) hflow μ μ₀ htr h1 hTop hpos hmass t ht Z x hcarrier hx
  obtain ⟨_,_,_,_,_,_,_,_,_,hd,hh,hD,hH⟩ := hField
  refine ⟨hd.differentiableAt.hasFDerivAt,hh.differentiableAt.hasFDerivAt,?_⟩
  let J := Finset.Ico (n+2) (N+1)
  let SI := ∑ j ∈ J, ‖impulse q L μ j t‖
  let SB := ∑ j ∈ J, Gamma q L j*groupedCost μ j t
  let τ := tau q L n
  let Rn := R L n
  have hRn : 0 < Rn := R_pos L n
  have hτ : 0 < τ := tau_pos q L n
  have hSum (a b : ℝ) (p m : ℕ) :
      (∑ j ∈ J, (a*‖impulse q L μ j t‖/(Rn/2)^p+
        b*Gamma q L j*groupedCost μ j t/(Rn/2)^m)) =
        a*SI/(Rn/2)^p+b*SB/(Rn/2)^m := by
    simp only [SI,SB,Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum,mul_assoc]
  change ‖fderiv ℝ U x‖ ≤ ∑ j ∈ J, (2*‖impulse q L μ j t‖/(Rn/2)^3+
    6*Gamma q L j*groupedCost μ j t/(Rn/2)^4) at hD
  change ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ ∑ j ∈ J, (6*‖impulse q L μ j t‖/(Rn/2)^4+
    24*Gamma q L j*groupedCost μ j t/(Rn/2)^5) at hH
  rw [hSum] at hD hH
  obtain ⟨hI,hB⟩ := DeepNeutralTail.weights hq hL hCI hCB ht.1 ht.1 n (n+1) N
    (fun j => ‖impulse q L μ j t‖) (fun j => groupedCost μ j t) hi hb
  obtain ⟨hG,hRatio⟩ := DeepNeutralTail.successor_ratios q L n
  rw [hRatio] at hI
  rw [hG] at hB
  apply pay (epsilon_pos (L_pos_of_log_eight_le hL) q n)
  · exact hI.trans_eq (by ring)
  · exact hB.trans_eq (by ring)
  · calc
      τ*‖fderiv ℝ U x‖ ≤ τ*(2*SI/(Rn/2)^3+6*SB/(Rn/2)^4) := mul_le_mul_of_nonneg_left hD hτ.le
      _ = 16*((τ/Rn^3)*SI)+96*((τ/Rn^4)*SB) := by field_simp [hRn.ne']; ring
  · calc
      (τ*Rn)*‖fderiv ℝ (fderiv ℝ U) x‖ ≤ (τ*Rn)*(6*SI/(Rn/2)^4+24*SB/(Rn/2)^5) :=
        mul_le_mul_of_nonneg_left hH (mul_pos hτ hRn).le
      _ = 96*((τ/Rn^3)*SI)+768*((τ/Rn^4)*SB) := by field_simp [hRn.ne']; ring

/-- First mixed interval of the finite Euler construction. The same
bounded-vorticity evolutions serve every angle. Only the lower unstable
coordinates are provisionally stopped. The factory supplies the physical
supports, full-age impulses, pair costs, and deep jets on that interval. -/
theorem initial_family {q Cfr rn ap:ℝ} (hq:3≤q)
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
      ∀ N : ℕ, ∀ p : Parameters q L BRef N,
      ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L BRef p (u 0) ψ),
      TriggeredHierarchyEulerParameterFamily.TagData (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (u 0) e ∧
      ∀ ψ H : ℝ, 0 ≤ H → H ≤ 1 →
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L BRef p (u 0) ψ
      (∀t∈Icc (0:ℝ) H,∀k<N,
        |ContinuousUnstableObservable.value (CenteredChart.axesCLM
          (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))).1|
            ≤BRef*Scales.ReferenceBox.width q L k)→
      ContinuationData q L δ rn CQ ap Rpair K H N μ μ0 Ω ∧
      (0<H→FinalData q L δ rn CQ C0 ap Rpair Cpair Cstar K H N μ μ0 Ω u ψ) ∧
      (0<H→TriggeredHierarchyInitialNeutralEnvelopesC1.InitialEnvelopes q L K N μ H)
      ∧ (0 < H → ∀ t ∈ Icc (0:ℝ) H, ∀ n : ℕ, ∀ x ∈ Metric.closedBall
          (TransportedCanonicalReference.reference 1 Ω t+(R L n:Plane)) (2*δ*R L n),
        DeepEstimate q L (256*Real.exp 64*(14*K+64)) (14*K+64) t N n μ x) := by
  dsimp only
  obtain ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,hK0,hChoose⟩ := TriggeredHierarchyMixedNeutralEnvelopesC1.exists_constants
      hq hCfr ε δ hε hδ hδmax hrn hap hapmax hrnmax degrees
  refine ⟨ηQ,hηQ,hηQ1,CQ,hCQ,Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,
    Cpair,hCpair,K0,hK0,?_⟩
  intro K hK
  obtain ⟨Cstar,hCstar,hSource⟩ := hChoose K hK
  refine ⟨Cstar,hCstar,?_⟩
  intro a ha u hu hA hV hU hC hR hDir Lbase
  obtain ⟨L,hBase,hNum,hFamily⟩ := hSource a ha u hu hA hV hU hC hR hDir Lbase
  refine ⟨L,hBase,hNum,?_⟩
  intro N p
  obtain ⟨e,_,he,_⟩ := TriggeredHierarchyEulerParameterFamily.exists_family p (u 0) hq
  refine ⟨e,he,?_⟩
  intro ψ H hH hH1 hSafe
  obtain ⟨hCont,hFinal,hEnv⟩ := hFamily p he ψ H hH hH1 hSafe
  refine ⟨hCont,hFinal,hEnv,?_⟩
  intro hHp t ht n x hx
  obtain ⟨hLower,_,_,_,hTopStrict⟩ := hFinal hHp
  obtain ⟨hCB,hCI,hBCost,hImpulse⟩ := hEnv hHp
  obtain ⟨hflow,_,_,_,_,htr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  let μ := TriggeredHierarchyFiniteTagDataC1.tag (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (u 0) e ψ
  let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity t
  have hMacro (j : ℕ) (hj : j ≤ N) (i : Fin 4) : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(R L j:Plane)) (δ*R L j) → μ j i t y = 0 := by
    have hCar : ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (Z+(R L j:Plane)) (3*δ*R L j/4) → μ j i t y = 0 := by
      rcases hj.lt_or_eq with hj'|rfl
      · obtain ⟨_,_,_,_,_,_,_,_,hPhysical⟩ := hLower j hj'
        exact ((hPhysical t ht).2.2 i).2.2.1
      · exact (hTopStrict t ht).2.1 i
    have hRad : 3*δ*R L j/4 ≤ δ*R L j := by nlinarith only [mul_nonneg hδ.le (R_pos L j).le]
    exact hCar.mono fun y hy hout => hy fun hin => hout (Metric.closedBall_subset_closedBall hRad hin)
  apply deep hq hNum.1 hδ.le hδmax hCI hCB hflow μ
    (TriggeredHierarchyFiniteTagDataC1.initialTag q L _ p (u 0) ψ) (fun j _ i => htr j i)
    (fun j hj i => (hTags j hj i).1) (fun j hj i => (hTags j hj i).2.1)
    (fun j hj i => (hTags j hj i).2.2.1) (fun j hj i => (hTags j hj i).2.2.2.1)
    ⟨ht.1,ht.2.trans hH1⟩ Z x hMacro hx
  · intro j hj
    have hj1 : 1 ≤ j := (by omega : 1 ≤ n+2).trans (Finset.mem_Ico.mp hj).1
    exact (hImpulse j hj1 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2.2 t ht
  · intro j hj
    exact (hBCost t ht j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2.2

end EulerLean.Patch.PhysicalNeutralGradientTails
