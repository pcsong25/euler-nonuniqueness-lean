import EulerLean.Patch.HierarchySourceArcContinuationC1
import EulerLean.Patch.HierarchySignedImpulseRemainderC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1

/-!
# Actual bounded-arc impulse rate with original age retained

Printed35--36,43--44. ONE arc producer retains every constant, ONE later
scale choice and all original outputs. Genuine first moments and density
scaling precede physical pair geometry. The actual concentrated cores give
variances internally. Both neutral products and generated impulse remain.
No chart-stage extrapolation, current-zero impulse or new phase is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcImpulseRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField
open scoped ENNReal Topology

/-- Actual conclusions only, never an incoming certificate. -/
def ArcImpulseRateData (q L:ℝ) (N nPrev:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (tin σ Cstar:ℝ):Prop:=
  let n:=nPrev+1
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let t:=time tin (Scales.tau q L n) σ
  let b:=fun i=>center (μ n i t)
  let c:=SourceRigidResidual.mean b
  let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ n)
  let F:=fun s=>HierarchyExteriorFiniteGradient.field q L N n strength (fun j i=>μ j i s)
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  (∀i,Integrable (fun x:Plane=>μ n i t x • x) volume ∧
    Integrable (fun y:Plane=>ν i y • y) volume ∧center (ν i)=d⁻¹ • b i) ∧
  (∀i j,‖b i-b j‖≤2*Cstar*d) ∧
  (‖GeneralPairs.m₁ b-c‖≤Cstar*d ∧‖GeneralPairs.m₂ b-c‖≤Cstar*d) ∧
  (∀i,Integrable (fun x:Plane=>μ n i t x*‖x-b i‖^2) volume ∧
    0≤variance (μ n i t) ∧variance (μ n i t)≤d^2) ∧
  (∑i:Fin 4,variance (μ n i t))≤4*d^2 ∧
  HasDerivAt I (centroidRate ω F t) t ∧
  ‖fderiv ℝ (F t) c‖≤64*Scales.h L^Scales.beta q ∧
  ‖deriv I t-fderiv ℝ (F t) c (I t)‖≤H*Γ*(12*Cstar^2+4)*d^2 ∧
  ‖deriv I t‖≤64*Scales.h L^Scales.beta q*‖I t‖+H*Γ*(12*Cstar^2+4)*d^2

theorem exists_one_large_L {q Tplus a Cinit cGap δ : ℝ} (hq : 3≤q)
    (hTplus : 0≤Tplus) (ha : a<0) (hCinit : 1≤Cinit)
    (hcGap : 0<cGap) (hδ : 0<δ) (hδmax : δ≤1/64)
    (u : ℝ→VortexState) (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈Vortex.collisionFree) :
    ∃ δarc>0,∃ cstar>0,cstar≤1/8 ∧∃ Cstar≥4,
    (∀ y:Configuration,Metric.infDist y
      (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2))≤2*δarc →
      (∀ i j:Fin 4,i≠j →2*cstar≤‖y i-y j‖) ∧∀ i j:Fin 4,‖y i-y j‖≤2*Cstar) ∧
    let r:=cstar/16
    let C0:=HierarchySourceArcDefectC1.allowance cstar Cstar Tplus
    ∃ η₀>0,η₀<1 ∧∃ CArc≥1,∀ L₀:ℝ,∃ L:ℝ,L₀≤L ∧ Real.log 8≤L ∧
      Real.log 2≤3*Scales.alpha q*L ∧ Scales.ScaleMarginsAt q L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧ Scales.eta q L n<η₀ ∧ Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧
      (∀ n:ℕ,(1+Tplus)*Scales.SourceArcErrorSmall.errorBound q L cstar Cstar (8*(CArc+Cinit)) n*
        Real.exp ((3/cstar^2)*Tplus)<δarc/4) ∧
    ∀ {T tin S : ℝ} (_hT : 0<T) (_hT1 : T≤1) (_htin : 0≤tin) (_hS : 0≤S) (_hST : S≤Tplus)
      {n N : ℕ} (_hnN : n≤N) (_hEnd : tin+Scales.tau q L n*S≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (_htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane), 0≤μ₀ k j x)
    (_hmass : ∀ k≤N, ∀ j, (∫ x:Plane,μ₀ k j x)=1)
    (_hCS : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (Z : ℝ→Plane) (_hZ : ContinuousOn Z (Icc tin (tin+Scales.tau q L n*S)))
    (_hcarrier : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n))
    (b0 : Fin 4→Plane)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] fun x=>DiskDensity.density (Scales.a q L n) (x-b0 i))
    (_hInitial : ∀ i, variance (μ n i tin)+(Scales.d q L n)^2*deficit (Scales.a q L n) (μ n i tin)
      ≤Cinit*(Scales.a q L n)^2)
    (_hInitial24 : ∀ i, (∫ x:Plane,μ n i tin x*‖x-center (μ n i tin)‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hInitialSupport : ∀ i,∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ n i tin))
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n))) →
          μ n i tin x=0)
    (_hSame : ∀ t∈Ioo tin (tin+Scales.tau q L n*S), ∀ k∈(Finset.range (N+1)).erase n,∀ l:Fin 4,
      ∀ᵐ x ∂(volume:Measure Plane),μ k l t x≠0 →∀ j∈Finset.univ.erase l,∀ᵐ y ∂(volume:Measure Plane),
        μ k j t y≠0 →cGap*Scales.d q L k≤‖x-y‖),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    ∀ θentry∈Icc (0:ℝ) (2*Real.pi),
    ‖Yc 0-SourceArcCenteredReference.reference (Circle.exp θentry) u 0‖*
      Real.exp ((3/cstar^2)*Tplus)≤δarc/4 →
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) S) ∧
      SourceRotationBudget.total S r strength ν Vn 0<C0 ∧
      HierarchySourceArcConcentrationC1.Concentration η r CArc (tin/τ) S ν un ∧
      (∀ s∈Icc (0:ℝ) S,(∑ j,variance (ν j s))≤4*CArc*η^2) ∧
      (∀ s∈Icc (0:ℝ) S,CArc*SupportScale.polynomialRadius η (tin/τ+s)<r/2) ∧
      (∀ s∈Icc (0:ℝ) S,Metric.infDist (Yc s) (SourceArcSetGeometry.arcSet Tplus
        (fun z=>centralState (u z).1 (u z).2))≤δarc/2) ∧
      (∀ θ∈Icc (0:ℝ) (2*Real.pi),∀ s∈Icc (0:ℝ) S,
        let R:=SourceArcCenteredReference.reference (Circle.exp θ) u
        let ρ:=128*Cstar*τ*Scales.h L^Scales.beta q+
          2*(1024/(2*cstar)^3+256*(Scales.h L)^3)*(8*(CArc+Cinit))*η^2
        ‖Yc s-R s‖≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) ∧
        Metric.infDist (Yc s) (SourceArcSetGeometry.arcSet Tplus
          (fun z=>centralState (u z).1 (u z).2))≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s)) ∧
      ∀nPrev:ℕ,n=nPrev+1→∀σ∈Icc (0:ℝ) S,
        time tin τ σ∈Ioo (0:ℝ) T→ArcImpulseRateData q L N nPrev μ tin σ Cstar :=by
  obtain ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η0,hη0,hη01,Ca,hCa,hChoose⟩:=
    HierarchySourceArcContinuationC1.exists_one_large_L hq hTplus ha hCinit hcGap hδ hδmax u hu hfree
  refine ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η0,hη0,hη01,Ca,hCa,?_⟩
  intro L0
  obtain ⟨L,hLower,hL,hScale,hMargins,hEta,hMargin,hError,hGiven⟩:=hChoose L0
  refine ⟨L,hLower,hL,hScale,hMargins,hEta,hMargin,hError,?_⟩
  intro T tin S hT hT1 htin hS hST n N hnN hEnd Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  intro θentry hθentry hEntry
  obtain ⟨hBI,hBB,hBudget,hCon,hVarN,hSmall,hTube,hCompare⟩:=
    hGiven hT hT1 htin hS hST hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop
      hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport
      hSame θentry hθentry hEntry
  refine ⟨hBI,hBB,hBudget,hCon,hVarN,hSmall,hTube,hCompare,?_⟩
  intro nPrev hn σ hσ ht
  subst n
  dsimp only [ArcImpulseRateData]
  classical
  let d:=Scales.d q L (nPrev+1)
  let τ:=Scales.tau q L (nPrev+1)
  let Γ:=Scales.Gamma q L (nPrev+1)
  let t:=time tin τ σ
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ (nPrev+1))
  let b:=fun i=>center (μ (nPrev+1) i t)
  let y:=fun i=>center (ν i σ)
  let c0:=SourceRigidResidual.mean b
  let Yc:=fun v i=>centers ν i v-SourceRigidResidual.mean (fun j=>centers ν j v)
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ (nPrev+1))
  let F:=fun v=>HierarchyExteriorFiniteGradient.field q L N (nPrev+1) strength (fun j i=>μ j i v)
  let I:=TransportMoment.centroid ω
  let H:=256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
  have hd:0<d:=Scales.d_pos q L (nPrev+1)
  have hΓ:0<Γ:=Scales.Gamma_pos q L (nPrev+1)
  have hCs0:0≤Cs:=by linarith only [hCs]
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have htStage:t∈Icc tin (tin+τ*S):=by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L (nPrev+1)).le hσ.1)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 (Scales.tau_pos q L (nPrev+1)).le)
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t htC).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t htC).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj i t htC) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMass (j:ℕ) (hj:j≤N) (i:Fin 4):(∫x:Plane,μ j i t x)=1:=
    (hProb j hj i).2.2.trans (hmass j hj i)
  have hMom (i:Fin 4):=SourceCenteredCarrierScalingC1.properties (r:=(1:ℝ)) hd
    (hNowTop (nPrev+1) hnN i) (hcarrier t htStage (nPrev+1) hnN i)
  have hY (i:Fin 4):y i=d⁻¹ • b i:=(hMom i).2.2.1
  have hPhysical (i:Fin 4):b i=d • y i:=by
    rw [hY,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hGeometry:=hGeom (Yc σ) ((hTube σ hσ).trans (by linarith only [hδa]))
  have hDiff (i j:Fin 4):Yc σ i-Yc σ j=y i-y j:=by
    dsimp only [Yc,y,ClusterCorrectedTransport.centers]
    rw [sub_sub_sub_comm,sub_self,sub_zero]
  have hDiam (i j:Fin 4):‖b i-b j‖≤2*Cs*d:=by
    rw [hPhysical,hPhysical,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    have hh:=hGeometry.2 i j
    rw [hDiff] at hh
    exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (by ring)
  have hQ:GeneralPairs.q b=((b 0-b 1)+(b 2-b 3))/2:=by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂];ring
  have hQBound:‖GeneralPairs.q b‖≤2*Cs*d:=by
    rw [hQ,norm_div]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact ((norm_add_le _ _).trans (add_le_add (hDiam 0 1) (hDiam 2 3))).trans_eq (by ring)
  have hMid1:GeneralPairs.m₁ b-c0=GeneralPairs.q b/2:=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c0,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMid2:GeneralPairs.m₂ b-c0=-(GeneralPairs.q b/2):=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c0,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMidBound1:‖GeneralPairs.m₁ b-c0‖≤Cs*d:=by
    rw [hMid1,norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith only [hQBound]
  have hMidBound2:‖GeneralPairs.m₂ b-c0‖≤Cs*d:=by
    rw [hMid2,norm_neg,norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith only [hQBound]
  have hRsmall:c/16/2≤1:=by linarith only [hcmax]
  have hCore (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b i) d→μ (nPrev+1) i t x=0:=by
    have hN:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center (ν i σ)) (1:ℝ)→ν i σ x=0:=by
      filter_upwards [(hCon.1 σ hσ i).2.2.2.2.2.2.1] with x hx
      intro hn
      apply hx
      exact fun hi=>hn (Metric.closedBall_subset_closedBall ((hSmall σ hσ).le.trans hRsmall) hi)
    simpa only [mul_one] using (hMom i).2.2.2.mpr hN
  have hBase:=HierarchySignedImpulseRemainderC1.at_time hT hq hL hδ hδmax hnN
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass (hCS (nPrev+1) hnN) (hμ (nPrev+1) hnN)
    t ht (Z t) (hcarrier t htStage)
  have hVar (i:Fin 4):Integrable (fun x:Plane=>μ (nPrev+1) i t x*‖x-b i‖^2) volume ∧
      0≤variance (μ (nPrev+1) i t) ∧variance (μ (nPrev+1) i t)≤d^2:=by
    have hPos:∀ᵐx∂(volume:Measure Plane),0≤μ (nPrev+1) i t x:=(hProb (nPrev+1) hnN i).2.1
    have hBound:∀ᵐx∂(volume:Measure Plane),μ (nPrev+1) i t x*‖x-b i‖^2≤μ (nPrev+1) i t x*d^2:=by
      filter_upwards [hPos,hCore i] with x hx hcx
      by_cases hin:x∈Metric.closedBall (b i) d
      · have hh:‖x-b i‖≤d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hx
      · simp only [hcx hin,zero_mul,le_refl]
    refine ⟨(hBase.1 i).2.2,integral_nonneg_of_ae (hPos.mono fun x hx=>mul_nonneg hx (sq_nonneg _)),?_⟩
    have hh:=integral_mono_ae (hBase.1 i).2.2
      ((memLp_one_iff_integrable.mp (hNow1 (nPrev+1) hnN i)).mul_const _) hBound
    simpa only [variance,b,integral_mul_const,hMass (nPrev+1) hnN i,one_mul] using hh
  have hSumVar:(∑i:Fin 4,variance (μ (nPrev+1) i t))≤4*d^2:=by
    calc
      _≤∑i:Fin 4,d^2:=Finset.sum_le_sum fun i _=>(hVar i).2.2
      _=4*d^2:=by simp
  have hProduct (i j:Fin 4) (hMid:‖(b i+b j)/2-c0‖≤Cs*d):
      ‖b i-b j‖*(‖(b i+b j)/2-c0‖+‖b i-b j‖)≤6*Cs^2*d^2:=by
    exact (mul_le_mul (hDiam i j) (add_le_add hMid (hDiam i j))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hCost:‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c0‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c0‖+‖GeneralPairs.d₂ b‖)+
      (∑i:Fin 4,variance (μ (nPrev+1) i t))≤(12*Cs^2+4)*d^2:=
    (add_le_add (add_le_add (hProduct 0 2 hMidBound1) (hProduct 1 3 hMidBound2)) hSumVar).trans_eq (by ring)
  have hH:0≤H:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤256)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    (Real.rpow_pos_of_pos (Scales.R_pos L nPrev) _).le
  have hRemainder:‖deriv I t-fderiv ℝ (F t) c0 (I t)‖≤H*Γ*(12*Cs^2+4)*d^2:=
    hBase.2.2.trans ((mul_le_mul_of_nonneg_left hCost (mul_nonneg hH hΓ.le)).trans_eq (by ring))
  have hCenter (i:Fin 4):b i∈Metric.closedBall (Z t+(Scales.R L (nPrev+1):Plane)) (δ*Scales.R L (nPrev+1)):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 (nPrev+1) hnN i)
      (hNowTop (nPrev+1) hnN i) (hProb (nPrev+1) hnN i).2.1 (hMass (nPrev+1) hnN i)
      (mul_pos hδ (Scales.R_pos L (nPrev+1))).le (hcarrier t htStage (nPrev+1) hnN i)).2.2
  have hMean:c0∈Metric.closedBall (Z t+(Scales.R L (nPrev+1):Plane)) (2*δ*Scales.R L (nPrev+1)):=by
    apply Metric.closedBall_subset_closedBall _ (NeutralClusterVelocityTaylor.mean_mem_closedBall b hCenter)
    have hh:=mul_nonneg hδ.le (Scales.R_pos L (nPrev+1)).le
    linarith only [hh]
  have hStrength (i:Fin 4):|strength i|=1:=by fin_cases i <;>norm_num [strength]
  have hGradient:=HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ.le hδmax hnN strength hStrength
    (fun j i=>μ j i t) (Z t) c0 (fun j hj i=>memLp_one_iff_integrable.mp (hNow1 j hj i))
    (fun j hj i=>(hProb j hj i).2.1) hMass (hcarrier t htStage) hMean
  refine ⟨fun i=>⟨(hMom i).1,(hMom i).2.1,(hMom i).2.2.1⟩,hDiam,⟨hMidBound1,hMidBound2⟩,
    hVar,hSumVar,hBase.2.1,hGradient.2.2,hRemainder,?_⟩
  calc
    _=‖(deriv I t-fderiv ℝ (F t) c0 (I t))+fderiv ℝ (F t) c0 (I t)‖:=
      congrArg norm (sub_add_cancel _ _).symm
    _≤‖deriv I t-fderiv ℝ (F t) c0 (I t)‖+‖fderiv ℝ (F t) c0 (I t)‖:=norm_add_le _ _
    _≤H*Γ*(12*Cs^2+4)*d^2+‖fderiv ℝ (F t) c0‖*‖I t‖:=
      add_le_add hRemainder (ContinuousLinearMap.le_opNorm _ _)
    _≤H*Γ*(12*Cs^2+4)*d^2+(64*Scales.h L^Scales.beta q)*‖I t‖:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hGradient.2.2 (norm_nonneg _))
    _=_:=add_comm _ _

end EulerLean.Patch.HierarchySourceArcImpulseRateC1
