import EulerLean.Patch.HierarchyQuietSelectedAuxiliaryEntranceC1
import EulerLean.Patch.TriggeredHierarchyTopInitialDataC1

/-!
# Actual balanced physical-zero disks of the SAME selected triggered family

Source printed69,56. ONE selected auxiliary producer retains its constants,
technical witness, current weighted capability and actual quiet/triggered
families. Original tag traces and genuine first rows precede the initial
centers and unsigned means. No new family, phase, scale or current mean law.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedInitialMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 QuietHierarchyEulerParameterFamily
open ReceiverShootingPhaseInterval (mStar psiMinus psiPlus cw CW)
open ReceiverCoefficient SignedCoefficient
open scoped ENNReal Topology

/-- OUTPUT only: the SAME actual triggered tags at physical zero, before any stage. -/
def InitialMeanData (q L B:ℝ) (N:ℕ) (p:Parameters q L B N) (u:ℝ→VortexState)
    {hq₁:1<q} (e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀k:Fin (N+1),
    let v0:=fun i:Fin 4=>if (k:ℕ)=N then
      rotation (Circle.exp ψ) (centralState (u 0).1 (u 0).2 i)
      else CenteredGeometry.configuration 1 (p.val k) 0 0 0 i
    let d:=Scales.d q L k
    let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ k i 0
    let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i)
    (∀i,μ i=InitialClusterEnergy.translatedDensity (Scales.a q L k)
      ((Scales.R L k:Plane)+d • v0 i)) ∧
    (∑i:Fin 4,v0 i)=0 ∧
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun y:Plane=>ρ i y • y) volume ∧
      center (μ i)=(Scales.R L k:Plane)+d • v0 i ∧
      center (ρ i)=d⁻¹ • (Scales.R L k:Plane)+v0 i) ∧
    SourceRigidResidual.mean (fun i=>center (μ i))=(Scales.R L k:Plane) ∧
    SourceRigidResidual.mean (fun i=>center (ρ i))=d⁻¹ • (Scales.R L k:Plane)

private theorem initial_mean_data {q L B:ℝ} {N:ℕ} {hq₁:1<q}
    (p:Parameters q L B N) (u:ℝ→VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e):
    InitialMeanData q L B N p u e:=by
  classical
  intro ψ k
  dsimp only
  let v0:=fun i:Fin 4=>if (k:ℕ)=N then
    rotation (Circle.exp ψ) (centralState (u 0).1 (u 0).2 i)
    else CenteredGeometry.configuration 1 (p.val k) 0 0 0 i
  let d:=Scales.d q L k
  let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ k i 0
  let ρ:=fun i=>CanonicalSpatialRescaling.density d 1 (μ i)
  have hkN:(k:ℕ)≤N:=Nat.le_of_lt_succ k.isLt
  have hd:0<d:=Scales.d_pos q L k
  have hTrace (i:Fin 4):μ i=TriggeredHierarchyInitialData.initialTag q L B p (u 0) ψ (k,i):=by
    simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hkN] using
      ((he ψ).2.2.2.2 (k,i)).2.1
  have hCenters (i:Fin 4):TriggeredHierarchyInitialData.centers q L B p (u 0) ψ (k,i)=
      (Scales.R L k:Plane)+d • v0 i:=by
    by_cases hk:(k:ℕ)=N
    · simp only [TriggeredHierarchyInitialData.centers,v0,d,hk,ite_true]
    · simp only [TriggeredHierarchyInitialData.centers,v0,if_neg hk,
        QuietHierarchyEulerParameterFamily.centers,d]
  have hDisk (i:Fin 4):μ i=InitialClusterEnergy.translatedDensity (Scales.a q L k)
      ((Scales.R L k:Plane)+d • v0 i):=by
    rw [hTrace i]
    funext x
    simp only [TriggeredHierarchyInitialData.initialTag,QuietHierarchyEulerParameterFamily.radii,
      TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg,hCenters]
  have hSum:(∑i:Fin 4,v0 i)=0:=by
    by_cases hk:(k:ℕ)=N
    · simp only [v0,if_pos hk,Fin.sum_univ_four,centralState_zero,centralState_one,
        centralState_two,centralState_three,map_neg,add_neg_cancel,zero_add]
    · simpa only [v0,if_neg hk,CenteredGeometry.configuration] using
        CenteredGeometry.points_sum (0:Plane)
          (Reconstruction.fromSaddle 1 (p.val k) 0 0).1 (Reconstruction.fromSaddle 1 (p.val k) 0 0).2
  have hOriginal:=TriggeredHierarchyFiniteTagDataC1.initial_impulse p (u 0) he ψ k hkN
  have hFirst (i:Fin 4):Integrable (fun x:Plane=>μ i x • x) volume:=hOriginal.1 i
  have hCenter (i:Fin 4):center (μ i)=(Scales.R L k:Plane)+d • v0 i:=by
    change (∫x:Plane,μ i x • x)=_
    rw [hTrace i]
    exact (TriggeredHierarchyInitialData.disk_moments p (u 0) ψ (k,i)).2.trans (hCenters i)
  have hNorm (i:Fin 4):=SpatialDensityMoments.first_moment hd (hFirst i)
  have hCenterN (i:Fin 4):center (ρ i)=d⁻¹ • (Scales.R L k:Plane)+v0 i:=by
    rw [(hNorm i).2,hCenter]
    rw [smul_add,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hMean (A:Plane) (s:ℝ):SourceRigidResidual.mean (fun i=>A+s • v0 i)=A:=by
    have he:SourceRigidResidual.mean (fun i=>A+s • v0 i)=
        (4:ℝ)⁻¹ • ∑i:Fin 4,(A+s • v0 i):=by
      norm_num [SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Complex.real_smul]
      ring
    rw [he,Finset.sum_add_distrib,←Finset.smul_sum,hSum,smul_zero,add_zero]
    simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  refine ⟨hDisk,hSum,fun i=>⟨hFirst i,(hNorm i).1,hCenter i,hCenterN i⟩,?_,?_⟩
  · change SourceRigidResidual.mean (fun i=>center (μ i))=(Scales.R L k:Plane)
    by_cases hk:(k:ℕ)=N
    · have hp:=TriggeredHierarchyTopInitialDataC1.properties p (u 0) he ψ
      simpa only [μ,hk] using hp.2.1
    · simp_rw [hCenter]
      exact hMean (Scales.R L k:Plane) d
  · change SourceRigidResidual.mean (fun i=>center (ρ i))=d⁻¹ • (Scales.R L k:Plane)
    by_cases hk:(k:ℕ)=N
    · have hp:=TriggeredHierarchyTopInitialDataC1.properties p (u 0) he ψ
      simpa only [ρ,μ,d,hk] using hp.2.2.1
    · simp_rw [hCenterN]
      simpa only [one_smul] using hMean (d⁻¹ • (Scales.R L k:Plane)) 1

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
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT :=by
  obtain ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=
    HierarchyQuietSelectedAuxiliaryEntranceC1.exists_constants hq hCfr hStar0 hc hcmax ε hε
      hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower⟩:=hFamilies N
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,initial_mean_data pquiet u hTop.2.1⟩

end EulerLean.Patch.HierarchyQuietSelectedInitialMeanC1
