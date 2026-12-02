import EulerLean.Patch.HierarchySourceArcComparisonC1
import EulerLean.Patch.HierarchyStageSourceNormCostC1
import EulerLean.Patch.HierarchySourceArcDefectC1
import EulerLean.Patch.SourceInheritedInitialConcentration
import EulerLean.Patch.SourceRotationBudget
import EulerLean.Patch.EssentialInitialLiteralNormConcentrationC1
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Scales.SourceEtaSmall
import EulerLean.Scales.SourceArcErrorSmall

/-!
# Actual inherited-age concentration on one stopped reference arc

Source PDF pp.23--24,35--36. ONE original isolated arc fixes its geometric
constants, then the zero-rotation allowance fixes the technical core and
concentration constants. Only afterward is the provisional variance
constant chosen as 8*(CArc+Cinit) and ONE L selected before every
cutoff and history. The SAME choice also makes the centered arc error
uniformly smaller than the prior geometric tolerance. ALL arc and
technical constants precede FOR EVERY later requested lower bound L0;
only the final L may depend on that later bound.
The SAME original transport and actual stage-only fields produce genuine
literal budget integrability before its estimate and concentration.
The entry age tin/tau is retained. The full supremum-plus-integral
budget, variance improvement and strict half-radius carrier improvement
are derived before retaining the SAME fixed-angle reference comparison.
Stopped arc/support/variance geometry
remains honest input; no nonexit, crossing or main theorem is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcConcentrationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField
open scoped ENNReal Topology

def Concentration (η r C spre S : ℝ) (ν : Fin 4 → ℝ → Plane → ℝ)
    (un : ℝ → Plane → Plane) : Prop :=
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let H:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  (∀ s∈Icc (0:ℝ) S, ∀ i,
    0≤variance (ν i s) ∧ 0≤deficit η (ν i s) ∧
    variance (ν i s)+deficit η (ν i s)≤C*η^2 ∧
    Integrable (fun x:Plane=>ν i s x*‖x-centers ν i s‖^24) volume ∧
    0≤(∫ x:Plane,ν i s x*‖x-centers ν i s‖^24) ∧
    (∫ x:Plane,ν i s x*‖x-centers ν i s‖^24)≤C*(η*(1+spre+s))^8 ∧
    (∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (centers ν i s) (C*SupportScale.polynomialRadius η (spre+s)) → ν i s x=0) ∧
    C*SupportScale.polynomialRadius η (spre+s)≤C*(2:ℝ)^(2/5:ℝ)*η^(1/45:ℝ) ∧
    C*(2:ℝ)^(2/5:ℝ)*η^(1/45:ℝ)<r) ∧
  (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), ∀ i,
    HasDerivAt (centers ν i) (TransportMoment.centroidRate (ν i) un s) s ∧
    ‖deriv (centers ν i) s-PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i‖≤
      C*η^2*(1+H s))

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
    (∀ s∈Icc (0:ℝ) S,∀ j,∀ᵐ x ∂(volume:Measure Plane),x∉Metric.ball (centers ν j s) r →ν j s x=0) →
    (∀ s∈Icc (0:ℝ) S,(∑ j,variance (ν j s))≤8*(CArc+Cinit)*η^2) →
    (∀ s∈Icc (0:ℝ) S,Metric.infDist (Yc s)
      (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2))≤2*δarc) →
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) S) ∧
      SourceRotationBudget.total S r strength ν Vn 0<C0 ∧
      Concentration η r CArc (tin/τ) S ν un ∧
      (∀ s∈Icc (0:ℝ) S,(∑ j,variance (ν j s))≤4*CArc*η^2) ∧
      (∀ s∈Icc (0:ℝ) S,CArc*SupportScale.polynomialRadius η (tin/τ+s)<r/2) ∧
      ∀ θ∈Icc (0:ℝ) (2*Real.pi),∀ s∈Icc (0:ℝ) S,
        let R:=SourceArcCenteredReference.reference (Circle.exp θ) u
        let ρ:=128*Cstar*τ*Scales.h L^Scales.beta q+
          2*(1024/(2*cstar)^3+256*(Scales.h L)^3)*(8*(CArc+Cinit))*η^2
        ‖Yc s-R s‖≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) ∧
        Metric.infDist (Yc s) (SourceArcSetGeometry.arcSet Tplus
          (fun z=>centralState (u z).1 (u z).2))≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) := by
  obtain ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,hArc⟩:=
    HierarchySourceArcComparisonC1.exists_constants hTplus ha u hu hfree
  let r:=c/16
  let C0:=HierarchySourceArcDefectC1.allowance c Cs Tplus
  let cf:=min cGap (min (2*c) 1)
  have hr : 0<r:=by positivity
  have hC00 : 0≤C0:=by dsimp only [C0,HierarchySourceArcDefectC1.allowance];positivity
  have hcf : 0<cf:=lt_min hcGap (lt_min (by positivity) (by norm_num))
  have hcf1 : cf≤1:=(min_le_right _ _).trans (min_le_right _ _)
  have hcfGap : cf≤cGap:=min_le_left _ _
  have hcfC : cf≤2*c:=(min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ηt,hηt,hηt1,Ca,hCa,hFull⟩:=EssentialInitialLiteralNormConcentrationC1.exists_constants
    (ι:=Fin 4) hr (by positivity : 0<2*c) (by dsimp only [r];linarith) hC00 (by linarith : 0≤Cinit)
  obtain ⟨ηs,hηs,_hηs1,hSupportSmall⟩:=SupportScale.exists_threshold (C:=Ca) (by linarith) (half_pos hr)
  let η₀:=min ηt ηs
  have hη₀ : 0<η₀:=lt_min hηt hηs
  refine ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,(min_le_left _ _).trans_lt hηt1,Ca,hCa,?_⟩
  intro L₀
  obtain ⟨Lη,_,_,hEta⟩:=Scales.SourceEtaSmall.exists_threshold hq hη₀ L₀
  obtain ⟨Le,_,_,hError⟩:=HierarchySourceArcDefectC1.exists_error_threshold hq hc
    (by linarith : 0≤8*(Ca+Cinit)) L₀
  let tol:=δa/(4*((1+Tplus)*Real.exp ((3/c^2)*Tplus)))
  have htol : 0<tol:=by dsimp only [tol];positivity
  obtain ⟨Lρ,_,_,hRho⟩:=Scales.SourceArcErrorSmall.exists_threshold hq hc
    (by linarith : 0≤Cs) (by linarith : 0≤8*(Ca+Cinit)) htol L₀
  let K:=65856+131072/cf
  have hK : 0≤K:=by dsimp only [K];positivity
  obtain ⟨Lc,hCostSmall⟩:=eventually_atTop.mp
    (Scales.ReferenceBox.eventually_all_small (B:=K*Tplus) (ε:=1) hq (mul_nonneg hK hTplus) (by norm_num))
  obtain ⟨L,hFinalLower,hL,hScale,hMargin,hMargins,_hvm,_hdm,_htm,_hbm⟩:=
    NormalizedSourceReceiverGeometry.exists_one_large_L hq (B:=0) (by norm_num)
      (ε:=1) (by norm_num) hδ hr.le ∅ (max (max L₀ (max Lη (max Le Lc))) Lρ)
  have hLower : max L₀ (max Lη (max Le Lc))≤L:=(le_max_left _ _).trans hFinalLower
  have hRhoAll (n:ℕ) : (1+Tplus)*Scales.SourceArcErrorSmall.errorBound q L c Cs (8*(Ca+Cinit)) n*
      Real.exp ((3/c^2)*Tplus)<δa/4:=by
    have hh:=hRho L ((le_max_right _ _).trans hFinalLower) n
    calc _=Scales.SourceArcErrorSmall.errorBound q L c Cs (8*(Ca+Cinit)) n*
            ((1+Tplus)*Real.exp ((3/c^2)*Tplus)):=by ring
         _<tol*((1+Tplus)*Real.exp ((3/c^2)*Tplus)):=
            mul_lt_mul_of_pos_right hh (by positivity)
         _=δa/4:=by dsimp only [tol];field_simp
  have hEtaAll:=hEta L ((le_max_left Lη (max Le Lc)).trans ((le_max_right L₀ _).trans hLower))
  have hErrorAll:=hError L ((le_max_left Le Lc).trans
    ((le_max_right Lη _).trans ((le_max_right L₀ _).trans hLower)))
  have hL0 : 0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hSmallK : K*Tplus*(Scales.h L)^2≤1:=by
    have hs:=(hCostSmall L ((le_max_right Le Lc).trans
      ((le_max_right Lη _).trans ((le_max_right L₀ _).trans hLower)))).2 0
    have hh : (Scales.h L)^2≤Scales.ReferenceBox.width q L 0:=by
      rw [Scales.ReferenceBox.width,Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq]
      simp only [Scales.R,Nat.cast_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,
        Real.exp_zero,Real.one_rpow,mul_one,Real.rpow_two]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact ((mul_le_mul_of_nonneg_left hh (mul_nonneg hK hTplus)).trans_lt hs).le
  refine ⟨L,(le_max_left _ _).trans hLower,hL,hScale,hMargins,hEtaAll,hMargin,hRhoAll,?_⟩
  intro T tin S hT hT1 htin hS hST n N hnN hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let ν₀:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i tin)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let A:=SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn
  let Bn:=SourceExteriorNormIdentification.materialNorm (2*r) strength (centers ν) Vn
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  let W:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) 0 s:ℝ)
  intro hSupp hVar hTube
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hη : 0<η:=(hEtaAll n).1
  have hηt : η<ηt:=((hEtaAll n).2.1).trans_le (min_le_left _ _)
  have hηs : η<ηs:=((hEtaAll n).2.1).trans_le (min_le_right _ _)
  have hε (j:Fin 4) : |strength j|=1:=by fin_cases j <;>norm_num [strength]
  have hTimeStage (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time tin τ s∈Icc tin (tin+τ*S):=by
    dsimp only [time];constructor <;>nlinarith only [hs.1,hs.2,hτ]
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time tin τ s∈Icc (0:ℝ) T:=
    ⟨htin.trans (hTimeStage s hs).1,(hTimeStage s hs).2.trans hEnd⟩
  have hCent (j:Fin 4):=SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hCS n hnN j) (hμ n hnN j)
  have hb (j:Fin 4) : ContinuousOn (centers ν j) (Icc (0:ℝ) S):=
    (hCent j).1.continuousOn.mono Icc_subset_uIcc
  have hCenterEq (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) :
      centers ν j s=d⁻¹ • centers (μ n) j (time tin τ s):=(hCent j).2.2.1 s hs |>.2.2
  have hsep (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i j:Fin 4) (hji:j≠i) : 2*c≤‖centers ν i s-centers ν j s‖:=by
    simpa only [sub_sub_sub_comm,sub_self,sub_zero] using (hGeom _ (hTube s hs)).1 i j hji.symm
  have hdiam (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i j:Fin 4) : ‖centers ν i s-centers ν j s‖≤2*Cs:=by
    simpa only [sub_sub_sub_comm,sub_self,sub_zero] using (hGeom _ (hTube s hs)).2 i j
  have hInverse (t:ℝ) (ht:t∈Icc tin (tin+τ*S)) :
      (t-tin)/τ∈Icc (0:ℝ) S ∧ time tin τ ((t-tin)/τ)=t:=by
    constructor
    · constructor
      · exact div_nonneg (sub_nonneg.mpr ht.1) hτ.le
      · exact (div_le_iff₀ hτ).mpr (by linarith only [ht.2])
    · dsimp only [time];field_simp;ring
  have hPoint (t:ℝ) (ht:t∈Icc tin (tin+τ*S)) (i j:Fin 4) (hji:j≠i) :
      cf*d≤‖centers (μ n) i t-centers (μ n) j t‖:=by
    obtain ⟨hs,he⟩:=hInverse t ht
    have hh:=hsep _ hs i j hji
    rw [hCenterEq _ hs i,hCenterEq _ hs j,he,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hd).le] at hh
    have hlow:=mul_le_mul_of_nonneg_left (hcfC.trans hh) hd.le
    simpa only [←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul,mul_comm d cf] using hlow
  have hSame' : ∀ t∈Ioo tin (tin+τ*S),∀ k∈(Finset.range (N+1)).erase n,∀ l:Fin 4,
      ∀ᵐ x ∂(volume:Measure Plane),μ k l t x≠0 →∀ j∈Finset.univ.erase l,∀ᵐ y ∂(volume:Measure Plane),
        μ k j t y≠0 →cf*Scales.d q L k≤‖x-y‖:=by
    intro t ht k hk l
    filter_upwards [hSame t ht k hk l] with x hx
    intro hnx j hj
    filter_upwards [hx hnx j hj] with y hy
    exact fun hny=>(mul_le_mul_of_nonneg_right hcfGap (Scales.d_pos q L k).le).trans (hy hny)
  obtain ⟨hAC,hHC0,hBC,hAI,hBI,hHI,hH2I,hCaps,hBCap,hCost⟩:=
    HierarchyStageSourceNormCostC1.cost_bound hT hq hL hScale hδ hδmax hr hcf hcf1 htin hS hnN hEnd
      (hMargin n) strength hε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
      Z hZ hcarrier hCenters hPoint hSame'
  have hW:=HierarchySourceArcDefectC1.bounds hT hq hL hScale hδ hδmax hr hc (by linarith : 0≤Cs)
    (by linarith : 0≤8*(Ca+Cinit)) (by dsimp only [r];linarith) hS hST hnN (hMargin n) (hErrorAll n).le
    htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    (fun s=>Z (time tin τ s)) (fun s hs=>hcarrier _ (hTimeStage s hs))
    (fun s hs=>hCenters _ (hTimeStage s hs)) hSupp hsep hdiam hVar
  have hBudgetEq : LiteralNormSourceSupport.budget r strength ν Vn 0=
      fun s=>SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn s+W s:=by
    funext s
    simp only [LiteralNormSourceSupport.budget,RotationCost.budget,SourceNormalizedNormCostC1.cost,
      deriv_zero,Pi.zero_apply,abs_zero,add_zero,W]
  have hBudgetI : Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=by
    rw [hBudgetEq]
    exact (((hAI.add hBI).add hHI).add hH2I).add hW.1
  have hBudgetCost : (∫ s in 0..S,LiteralNormSourceSupport.budget r strength ν Vn 0 s)≤
      1+Tplus*(3/c+2*Cs+1):=by
    rw [hBudgetEq,intervalIntegral.integral_add (hCost S ⟨hS,le_rfl⟩).1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hW.1)]
    have hcst:=(hCost S ⟨hS,le_rfl⟩).2
    have hwst:=(hW.2.2 S ⟨hS,le_rfl⟩).1
    have hnc : K*S*(Scales.h L)^2≤1:=by
      calc _≤K*Tplus*(Scales.h L)^2:=mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hST hK) (sq_nonneg _)
           _≤1:=hSmallK
    have hw : S*(3/c+2*Cs+1)≤Tplus*(3/c+2*Cs+1):=
      mul_le_mul_of_nonneg_right hST (by positivity)
    change _≤K*S*(Scales.h L)^2 at hcst
    linarith only [hcst,hwst,hnc,hw]
  have hBudgetBound : (∫ s in 0..S,LiteralNormSourceSupport.budget r strength ν Vn 0 s)<C0:=by
    dsimp only [C0,HierarchySourceArcDefectC1.allowance]
    linarith only [hBudgetCost]
  obtain ⟨hVC,hSlice,hGC,hHC,hDC,hReceive,hOpen,hV1,hG1,hInterior⟩:=
    RestartedHierarchyNormalizedSourceRegularityC1.properties hL hδ.le hδmax hr htin hS hnN hEnd
      (hMargin n) strength hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hμ Z hZ hcarrier hCenters
  have hMaterialTube (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (j:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν j s) (2*r)):=
    hInterior s hs j x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr])))
  have hBprops:=SourceExteriorMaterialNormC1.properties (by positivity : 0<2*r) (by positivity : 0<2*c)
    strength hb hsep hVC (fun s hs _=>⟨hs,mem_univ _⟩) hOpen hG1 hMaterialTube
  have hActualBound : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),∀ i j x,
      x∈Metric.closedBall (centers ν j s) (2*r) →
      ‖materialJacobian (Function.uncurry Vn)
        (PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i) (s,x)‖≤
          LiteralNormSourceSupport.budget r strength ν Vn 0 s:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with s hs
    intro i j x hx
    have hp:=(hBprops.2.2 s hs).2.2.2.2 i j x hx
    obtain ⟨hA0,hB0,hH0⟩:=SourceExteriorNormIdentification.norms_nonneg (2*r) strength (centers ν) Vn s
    have hW0 : 0≤W s:=(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) 0 s).coe_nonneg
    apply hp.trans
    rw [hBudgetEq]
    change Bn s≤A s+Bn s+Hn s+(Hn s)^2+W s
    nlinarith only [hA0,hH0,hW0,sq_nonneg (Hn s)]
  have hGradClock : τ*Scales.h L^Scales.beta q≤(Scales.h L)^2:=by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq]
    have hR:=Scales.ExteriorHierarchySums.radius_power_le_one hL0 (Scales.alpha_pos hq).le n
    rw [Real.rpow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) hR
  have hh8 : Scales.h L≤1/8:=Scales.exp_neg_L_le_one_eighth hL
  have hInstantOne (s:ℝ) (hs:s∈Icc (0:ℝ) S) : A s≤1:=by
    have ha:=(hCaps s hs).1
    have hh : 64*τ*Scales.h L^Scales.beta q≤1:=by
      have hbnd:=mul_le_mul_of_nonneg_left hGradClock (by norm_num : (0:ℝ)≤64)
      nlinarith only [hbnd,hh8,Scales.h_pos L,sq_nonneg (Scales.h L-1/8)]
    exact ha.trans hh
  have hInst (s:ℝ) (hs:s∈Icc (0:ℝ) S) : A s+|(0:ℝ→ℝ) s|≤C0:=by
    have hlow : 1≤C0:=by
      have hh : 0≤Tplus*(3/c+2*Cs+1):=by positivity
      dsimp only [C0,HierarchySourceArcDefectC1.allowance]
      linarith only [hh]
    simpa only [Pi.zero_apply,abs_zero,add_zero] using (hInstantOne s hs).trans hlow
  have hBdd : BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) S):=by
    refine ⟨1,?_⟩
    rintro z ⟨s,hs,rfl⟩
    simpa only [SourceRotationBudget.instantaneous,Pi.zero_apply,abs_zero,zero_add] using hInstantOne s hs
  have hSup : sSup (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) S)≤1:=by
    apply csSup_le ((show (Icc (0:ℝ) S).Nonempty from ⟨0,⟨le_rfl,hS⟩⟩).image _)
    rintro z ⟨s,hs,rfl⟩
    simpa only [SourceRotationBudget.instantaneous,Pi.zero_apply,abs_zero,zero_add] using hInstantOne s hs
  have hTotal : SourceRotationBudget.total S r strength ν Vn 0<C0:=by
    dsimp only [SourceRotationBudget.total,C0,HierarchySourceArcDefectC1.allowance]
    linarith only [hSup,hBudgetCost]
  have hCore : Scales.a q L n/d=η:=by
    dsimp only [d,η,Scales.a]
    exact mul_div_cancel_left₀ _ hd.ne'
  have ht0 : tin∈Icc (0:ℝ) T:=⟨htin,by nlinarith only [hEnd,hτ,hS]⟩
  have hInitialN (i:Fin 4):=SourceInheritedInitialConcentration.at_time hd (Scales.a_pos q L n)
    (by linarith : 0≤Cinit) hτ hflow (htr n hnN i) (hDisk i) tin ht0
    (by simpa only [hCore] using hInitialSupport i) (hInitial i)
    (by simpa only [hCore] using hInitial24 i)
  have hIP (i:Fin 4):=hInitialN i
  simp only [hCore] at hIP
  have hNpos (i:Fin 4) := (hIP i).2.2.2.2.1
  have hNheight (i:Fin 4) := (hIP i).2.2.2.2.2.1
  have hNmass (i:Fin 4) := (hIP i).2.2.2.2.2.2.1
  have hIBounds (i:Fin 4) := (hIP i).2.2.2.2.2.2.2
  have hInitN (i:Fin 4) := (hIBounds i).2.2.2.2.2.2.2.2.2.2.2.1
  have hInit24N (i:Fin 4) := (hIBounds i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInitSupportN (i:Fin 4) := (hIBounds i).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTimeAge : tin/τ+S≤η^(-1/2:ℝ):=by
    calc tin/τ+S=(tin+τ*S)/τ:=by field_simp
         _≤1/τ:=(div_le_div_of_nonneg_right (hEnd.trans hT1) hτ.le)
         _≤η^(-1/2:ℝ):=Scales.inv_tau_le_eta_neg_half hq hL0 n
  obtain ⟨hNF,_hNC,_hNtotal,hNtags,hNjoint,_hNtotalInitial,hNinitial,_hNrows,hUnC,hNspeed⟩:=
    SourceRestartedNormalizedTransportC1.source_data hd (Scales.Gamma_pos q L n) rfl htin hS hEnd
      hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hμ n hnN)
  obtain ⟨Us,hUs,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hNspeed
  have hε2 (i:Fin 4) : strength i^2=1:=by fin_cases i <;>norm_num [strength]
  have hεsum : ∑ i:Fin 4,strength i=0:=by simp [strength,Fin.sum_univ_succ]
  have hZeroAC : AbsolutelyContinuousOnInterval (0:ℝ→ℝ) 0 S:=
    (contDiff_const : ContDiff ℝ 1 (0:ℝ→ℝ)).contDiffOn.absolutelyContinuousOnInterval
  have hFullActual:=hFull hη hηt hS strength ν ν₀ hε2 hεsum hNF hNtags
    (fun i=>(hNinitial i).1) (fun i=>(hNinitial i).2)
    hNpos hNheight hNmass hInitN
    (spre:=tin/τ) (div_nonneg htin hτ.le) hTimeAge
    hInit24N hInitSupportN
    hNjoint hUnC hUs hAo hCo hRange.le hspeed hmod
    (fun s hs i j hij=>hsep s hs i j hij.symm) hVC
    (fun s hs=>(hSlice s hs).1) (fun s hs=>(hSlice s hs).2) hGC hHC
    (fun s hs x hx=>(hDC (s,x) ⟨hs,hx⟩).1) hReceive hOpen hV1 hG1 hInterior
    hBudgetI hActualBound hZeroAC hInst hBudgetBound.le
  refine ⟨hBudgetI,hBdd,hTotal,hFullActual,?_,?_,?_⟩
  · intro s hs
    calc (∑ j:Fin 4,variance (ν j s))≤∑ j:Fin 4,Ca*η^2:=by
           apply Finset.sum_le_sum
           intro j _
           have hp:=(hFullActual.1 s hs j)
           linarith only [hp.2.1,hp.2.2.1]
         _=4*Ca*η^2:=by simp;ring
  · intro s hs
    exact hSupportSmall η hη hηs (tin/τ+s) (add_nonneg (div_nonneg htin hτ.le) hs.1)
      ((add_le_add_right hs.2 _).trans hTimeAge)

  · intro θ hθ
    have hCompare:=hArc T q L δ S tin hT hq hL hScale hδ hδmax ⟨hS,hST⟩ htin n N hnN hEnd
      Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
      θ hθ r hr (by dsimp only [r];linarith) (hMargin n)
      (fun s=>Z (time tin τ s)) (8*(Ca+Cinit)) η (by linarith) hη.le
      (fun s hs=>hcarrier _ (hTimeStage s (Ioo_subset_Icc_self hs)))
      (fun s hs=>hCenters _ (hTimeStage s (Ioo_subset_Icc_self hs)))
      (fun s hs=>hSupp s (Ioo_subset_Icc_self hs))
      (fun s hs=>hVar s (Ioo_subset_Icc_self hs)) hTube
    exact hCompare.2.2

end EulerLean.Patch.HierarchySourceArcConcentrationC1
