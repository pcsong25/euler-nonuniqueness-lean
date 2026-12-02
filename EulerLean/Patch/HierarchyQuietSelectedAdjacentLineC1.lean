import EulerLean.Patch.HierarchyQuietSelectedInitialMeanC1
import EulerLean.Patch.HierarchyAdjacentMeanNormalizedLineC1

/-!
# Original adjacent line of the SAME selected triggered evolution

Source printed56,69. ONE selected physical-zero producer retains all
constants, one L before ALL cutoffs, the SAME quiet datum and all angles.
Original RLF/tag/partition and balanced disks internally supply the actual
adjacent-line theorem. Only honest CURRENT macro/adjacent stops are queried.
No future duration, late scalar smallness, phase, crossing or reset is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedAdjacentLineC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open QuietHierarchyEulerParameterFamily
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open scoped ENNReal Topology

/-- OUTPUT only: literal current-stop application on the SAME selected family. -/
def AdjacentLineCapability (q L B δ cGap:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q} (e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,
    let Ω:=(e ψ).vorticity
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let v0:=fun (k:ℕ) (i:Fin 4)=>if hk:k≤N then
      if k=N then rotation (Circle.exp ψ) (centralState (u 0).1 (u 0).2 i)
      else CenteredGeometry.configuration 1 (p.val ⟨k,Nat.lt_succ_of_le hk⟩) 0 0 0 i
      else 0
    ∀n:ℕ,n+1≤N→∀T:ℝ,0<T→T≤1→
    (∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ j i t y=0)→
    ∀σ:ℝ→ℕ→ℝ,
    (∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),cGap≤σ t k ∧ σ t k≤1)→
    (∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),∀i:Fin 4,∀j∈Finset.univ.erase i,
      σ t k*Scales.d q L k≤‖centroid (μ k i) t-centroid (μ k j) t‖)→
    (∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ k i) t) (σ t k*Scales.d q L k/32)→μ k i t y=0)→
    ∀tin S:ℝ,0≤tin→0≤S→tin+Scales.tau q L n*S≤T→
    let u:=fun t=>canonicalVelocity (Ω t)
    let Z:=TransportedCanonicalReference.reference 1 Ω
    let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
    let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) u t
    let Kspeed:=256/cGap^2+8/cGap
    let v:=Scales.Gamma q L n/Scales.d q L n
    let Cline:=2*Kspeed+272
    let g:=fun t=>c n t-c (n+1) t
    let gr:=fun t=>r n t-r (n+1) t
    ((∀t∈Icc (0:ℝ) T,∀j≤N,∀i,
      MemLp (μ j i t) 1 volume ∧ MemLp (μ j i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ j i t y) ∧ (∫y:Plane,μ j i t y)=1 ∧
      Integrable (fun y:Plane=>μ j i t y • y) volume ∧
      centroid (μ j i) t∈Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) ∧
      Integrable (fun y:Plane=>μ j i t y • u t y) volume) ∧
    (∀k∈Icc n (n+1),AbsolutelyContinuousOnInterval (c k) 0 T ∧
      ContinuousOn (r k) (Icc 0 T) ∧ Integrable (r k) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      ∀t∈Ioo (0:ℝ) T,HasDerivAt (c k) (r k t) t ∧
        ‖r k t-u t (Z t)‖≤136*Scales.h L^Scales.beta q*Scales.R L k+
          Kspeed*(Scales.Gamma q L k/Scales.d q L k)) ∧
    AbsolutelyContinuousOnInterval g 0 T ∧ ContinuousOn gr (Icc 0 T) ∧
    Integrable gr ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∀t∈Ioo (0:ℝ) T,HasDerivAt g (gr t) t ∧
      ‖gr t‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)) ∧
    (∀t∈Icc (0:ℝ) T,g t=g 0+∫s in 0..t,gr s) ∧
    ∀t∈Icc (0:ℝ) T,‖g t-g 0‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)*t) ∧
    (∀k∈Icc n (n+1),∀i,
      μ k i 0=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i) ∧
      Integrable (fun y:Plane=>μ₀ k i y • y) volume ∧
      Integrable (fun y:Plane=>μ k i 0 y • y) volume ∧
      centroid (μ k i) 0=(Scales.R L k:Plane)+Scales.d q L k • v0 k i) ∧
    HierarchyAdjacentMeanNormalizedLineC1.NormalizedData q L tin S Cline n g gr

private theorem adjacent_line_data {q L B δ cGap:ℝ} {N:ℕ} {hq₁:1<q}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (hc:0<cGap) (hMargin:Scales.h L/4≤δ)
    (p:Parameters q L B N) (u:ℝ→VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e)
    (hInitial:InitialMeanData q L B N p u e):
    AdjacentLineCapability q L B δ cGap N p u e:=by
  classical
  intro ψ
  dsimp only
  intro n hnN T hT hT1 hcarrier σ hσ hsep hCore tin S htin hS hEnd
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let v0:=fun (k:ℕ) (i:Fin 4)=>if hk:k≤N then
    if k=N then rotation (Circle.exp ψ) (centralState (u 0).1 (u 0).2 i)
    else CenteredGeometry.configuration 1 (p.val ⟨k,Nat.lt_succ_of_le hk⟩) 0 0 0 i
    else 0
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPartition,htr,hProps,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hBalanced (k:ℕ) (hk:k∈Icc n (n+1)):(∑i:Fin 4,v0 k i)=0:=by
    have hkN:k≤N:=hk.2.trans hnN
    have hh:=(hInitial ψ ⟨k,Nat.lt_succ_of_le hkN⟩).2.1
    simpa only [v0,dif_pos hkN] using hh
  have hDisk (k:ℕ) (hk:k∈Icc n (n+1)) (i:Fin 4):
      μ₀ k i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i):=by
    have hkN:k≤N:=hk.2.trans hnN
    have hTrace:μ k i 0=μ₀ k i:=by
      simpa only [μ,μ₀,TriggeredHierarchyFiniteTagDataC1.tag,
        TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hkN] using
        ((he ψ).2.2.2.2 (⟨k,Nat.lt_succ_of_le hkN⟩,i)).2.1
    have hh:=(hInitial ψ ⟨k,Nat.lt_succ_of_le hkN⟩).1 i
    have hEq:μ₀ k i=InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i):=by
      rw [←hTrace]
      simpa only [μ,v0,dif_pos hkN] using hh
    exact Eventually.of_forall (fun y=>congrFun hEq y)
  exact HierarchyAdjacentMeanNormalizedLineC1.bound hT hT1 hq hL hScale hδ hδmax hc hMargin hnN
    strength (fun i=>by fin_cases i <;> norm_num [strength]) hflow hΩtr hΩ1 hΩTop μ μ₀
    (fun k hk i=>htr k i) (Eventually.of_forall (fun y=>congrFun hPartition y))
    (fun k hk i=>(hProps k hk i).1) (fun k hk i=>(hProps k hk i).2.1)
    (fun k hk i=>(hProps k hk i).2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.1)
    (fun k hk i=>(hProps k hk i).2.2.2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.2.2)
    hcarrier σ hσ hsep hCore v0 hBalanced hDisk tin S htin hS hEnd

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT :=by
  obtain ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedInitialMeanC1.exists_constants hq hCfr hStar0 hc hcmax ε hε
      hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial⟩:=hFamilies N
  have hInitialMargin:∀j:ℕ,Scales.a q L j+2*Scales.d q L j≤δ*Scales.R L j/2:=by
    rcases hNumeric with ⟨_,_,_,_,_,_,_,_,_,_,hh,_⟩
    exact hh
  have hAt0:=hInitialMargin 0
  have hR0:Scales.R L 0=1:=by simp only [Scales.R,Nat.cast_zero,zero_pow (by decide:2≠0),mul_zero,Real.exp_zero]
  have hd0:Scales.d q L 0=Scales.h L:=by simp only [Scales.d,hR0,Real.one_rpow,mul_one]
  rw [hR0,hd0,mul_one] at hAt0
  have hMargin:Scales.h L/4≤δ:=by
    linarith only [hAt0,(Scales.a_pos q L 0).le,(Scales.h_pos L).le,hδ.le]
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,
    adjacent_line_data hq hNumeric.1 hNumeric.2.1 hδ.le hδmax hc hMargin pquiet u hTop.2.1 hInitial⟩

end EulerLean.Patch.HierarchyQuietSelectedAdjacentLineC1
