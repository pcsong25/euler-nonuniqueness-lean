import EulerLean.Patch.HierarchySourceArcConcentrationC1
import EulerLean.Patch.SourceArcStopMonitorsC1
import EulerLean.Foundation.ContinuousSupportStop
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Actual inherited-age arc concentration without observed stopping inputs

Source PDF pp.35--36. The prior arc and concentration constants precede
EVERY later lower bound for ONE global L. A later initial-radius threshold
is imposed before that L. Original transport and inherited entry data
derive the initial strict support/variance bounds. ONE full-horizon
continuous Osgood flow representative constructs the genuine raw support
radius; actual total variance and distance to the SAME fixed arc are
continuous before the existing first-contact theorem is applied.

Every stopped prefix retains the ORIGINAL physical flow and original
entry age. Its improved density carrier returns through the WHOLE-horizon
radius equivalence; independently selected prefix maps are never equated.
The actual closed support, variance and arc monitors improve together.
S=0 is handled directly. The SAME supplied fixed entry angle/discrepancy,
stage coarse carriers/localization and other-index gaps remain honest
inputs. No phase selection, transverse crossing or main theorem is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcContinuationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 MaterialStreamHessian Vortex ConfigurationField
open scoped ENNReal Topology

private theorem open_carrier_of_closed {μ : Plane→ℝ} {b : Plane} {r : ℝ}
    (hs : ∀ᵐ x ∂(volume:Measure Plane),x∉Metric.closedBall b r → μ x=0) :
    ∀ᵐ x ∂(volume:Measure Plane),x∉Metric.ball b r → μ x=0 := by
  have hn : ∀ᵐ x ∂(volume:Measure Plane),x∉Metric.sphere b r:=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere (volume:Measure Plane) b r)
  filter_upwards [hs,hn] with x hx hnx
  intro hout
  apply hx
  intro hin
  apply hnx
  exact Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hin)
    (le_of_not_gt (fun hh=>hout (Metric.mem_ball.mpr hh))))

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
      ∀ θ∈Icc (0:ℝ) (2*Real.pi),∀ s∈Icc (0:ℝ) S,
        let R:=SourceArcCenteredReference.reference (Circle.exp θ) u
        let ρ:=128*Cstar*τ*Scales.h L^Scales.beta q+
          2*(1024/(2*cstar)^3+256*(Scales.h L)^3)*(8*(CArc+Cinit))*η^2
        ‖Yc s-R s‖≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) ∧
        Metric.infDist (Yc s) (SourceArcSetGeometry.arcSet Tplus
          (fun z=>centralState (u z).1 (u z).2))≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) := by
  obtain ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,hChoose⟩:=
    HierarchySourceArcConcentrationC1.exists_one_large_L hq hTplus ha hCinit hcGap hδ hδmax u hu hfree
  let r:=c/16
  have hr : 0<r:=by positivity
  refine ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,?_⟩
  intro L₀
  obtain ⟨ηi,hηi,_hηi1,hInitialSmall⟩:=SupportScale.exists_threshold
    (show 0≤Cinit by linarith) (half_pos hr)
  obtain ⟨Li,_,_,hEtaInitial⟩:=Scales.SourceEtaSmall.exists_threshold hq hηi L₀
  obtain ⟨L,hLower,hL,hScale,hMargins,hEtaAll,hMargin,hRhoAll,hHistory⟩:=hChoose (max L₀ Li)
  have hηInit:=hEtaInitial L ((le_max_right _ _).trans hLower)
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
  let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
  let Earc:=SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2)
  let κ:=3/c^2
  let ρ:=Scales.SourceArcErrorSmall.errorBound q L c Cs (8*(Ca+Cinit)) n
  intro θentry hθentry hEntry
  let R:=SourceArcCenteredReference.reference (Circle.exp θentry) u
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hη : 0<η:=(hEtaAll n).1
  have hκ : 0≤κ:=by dsimp only [κ];positivity
  have hρ : 0≤ρ:=by
    have hh:=Scales.h_pos L
    have ht:=Scales.tau_pos q L n
    dsimp only [ρ,Scales.SourceArcErrorSmall.errorBound];positivity
  have hExp : 1≤Real.exp (κ*Tplus):=Real.one_le_exp (mul_nonneg hκ hTplus)
  have hRho : (1+Tplus)*ρ*Real.exp (κ*Tplus)<δa/4:=hRhoAll n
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
  have hNp (i:Fin 4):=(hIP i).2.2.2.2.1
  have hNh (i:Fin 4):=(hIP i).2.2.2.2.2.1
  have hNm (i:Fin 4):=(hIP i).2.2.2.2.2.2.1
  have hIB (i:Fin 4):=(hIP i).2.2.2.2.2.2.2
  have hInitN (i:Fin 4):=(hIB i).2.2.2.2.2.2.2.2.2.2.2.1
  have hSuppN (i:Fin 4):=(hIB i).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hN0 (i:Fin 4) : ν i 0=ν₀ i:=by
    funext x
    simp only [ν,ν₀,SourceNormalizationExteriorC1.components,time,mul_zero,add_zero]
  let age:=tin/τ
  let R0:=Cinit*SupportScale.polynomialRadius η age
  have hAge : 0≤age:=div_nonneg htin hτ.le
  have hAgeEnd : age+S≤η^(-1/2:ℝ):=by
    calc age+S=(tin+τ*S)/τ:=by dsimp only [age];field_simp
         _≤1/τ:=div_le_div_of_nonneg_right (hEnd.trans hT1) hτ.le
         _≤η^(-1/2:ℝ):=Scales.inv_tau_le_eta_neg_half hq (Scales.L_pos_of_log_eight_le hL).le n
  have hR0 : 0≤R0:=by dsimp only [R0,SupportScale.polynomialRadius];positivity
  have hR0small : R0<r/2:=hInitialSmall η hη ((hηInit n).2.1) age hAge (by linarith only [hAgeEnd,hS])
  have hInitCarrier (i:Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (centers ν i 0) R0 →ν₀ i x=0:=by
    simpa only [ClusterCorrectedTransport.centers,hN0] using hSuppN i
  have hInitCarrier0 (i:Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (centers ν i 0) R0 →ν i 0 x=0:=by rw [hN0];exact hInitCarrier i
  have hD0 (i:Fin 4) : 0≤deficit η (ν₀ i):=by
    have hOrigin : ∀ᵐ x ∂(volume:Measure Plane),
        x∉Metric.closedBall (0:Plane) (‖centers ν i 0‖+R0) →ν₀ i x=0:=by
      filter_upwards [hInitCarrier i] with x hx
      intro hout
      apply hx
      intro hin
      have htri : ‖x‖≤‖x-centers ν i 0‖+‖centers ν i 0‖:=by
        simpa only [sub_add_cancel] using norm_add_le (x-centers ν i 0) (centers ν i 0)
      apply hout
      simp only [Metric.mem_closedBall,dist_zero_right]
      have hh:=Metric.mem_closedBall.mp hin
      rw [dist_eq_norm] at hh
      linarith only [hh,htri]
    exact BallRearrangement.deficit_nonneg hη ((hIP i).2.2.2.1 1) (hNp i) (hNh i) (hNm i) hOrigin
  have hVar0 : (∑ i:Fin 4,variance (ν i 0))<8*(Ca+Cinit)*η^2:=by
    have hb : (∑ i:Fin 4,variance (ν i 0))≤4*Cinit*η^2:=by
      calc _≤∑ i:Fin 4,Cinit*η^2:=by
             apply Finset.sum_le_sum
             intro i _
             rw [hN0]
             linarith only [hInitN i,hD0 i]
           _=4*Cinit*η^2:=by simp;ring
    nlinarith only [hb,sq_pos_of_pos hη,hCa,hCinit]
  have hRefMember : R 0∈Earc:=
    (SourceArcCenteredReference.arc_properties hTplus ha u hu hfree θentry hθentry).2 0 ⟨le_rfl,hTplus⟩ |>.1
  have hDist0 : Metric.infDist (Yc 0) Earc<2*δa:=by
    have hdif : ‖Yc 0-R 0‖≤δa/4:=by
      nlinarith only [hEntry,mul_le_mul_of_nonneg_left hExp (norm_nonneg (Yc 0-R 0))]
    have hd : Metric.infDist (Yc 0) Earc≤‖Yc 0-R 0‖:=by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hRefMember (x:=Yc 0)
    linarith only [hdif,hd,hδa]
  have hArcImprovement (σ:ℝ) (hσ:σ∈Icc (0:ℝ) S)
      (hCmp : Metric.infDist (Yc σ) Earc≤(‖Yc 0-R 0‖+σ*ρ)*Real.exp (κ*σ)) :
      Metric.infDist (Yc σ) Earc≤δa/2:=by
    have hσp : σ≤Tplus:=hσ.2.trans hST
    have hEx : Real.exp (κ*σ)≤Real.exp (κ*Tplus):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσp hκ)
    have hb : (‖Yc 0-R 0‖+σ*ρ)*Real.exp (κ*σ)≤
        (‖Yc 0-R 0‖+Tplus*ρ)*Real.exp (κ*Tplus):=
      mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_right hσp hρ) _) hEx
        (Real.exp_pos _).le (by positivity)
    have he : Tplus*ρ*Real.exp (κ*Tplus)≤(1+Tplus)*ρ*Real.exp (κ*Tplus):=by
      have hh:=mul_nonneg hρ (Real.exp_pos (κ*Tplus)).le
      nlinarith only [hh]
    nlinarith only [hCmp,hb,hEntry,hRho,he]
  have hApply (σ:ℝ) (hσ:σ∈Icc (0:ℝ) S):=
    hHistory (T:=T) (tin:=tin) (S:=σ) hT hT1 htin hσ.1 (hσ.2.trans hST) hnN
      (show tin+τ*σ≤T from (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin).trans hEnd)
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ Z
      (hZ.mono (Icc_subset_Icc le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin)))
      (fun t ht=>hcarrier t ⟨ht.1,ht.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin)⟩)
      (fun t ht=>hCenters t ⟨ht.1,ht.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin)⟩)
      b0 hDisk hInitial hInitial24 hInitialSupport
      (fun t ht=>hSame t ⟨ht.1,ht.2.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin)⟩)
  obtain ⟨hNF,_hNC,_hNT,hNtr,hNjoint,_hNΩ,hNinitial,_hNrows,hUnC,hNspeed⟩:=
    SourceRestartedNormalizedTransportC1.source_data hd (Scales.Gamma_pos q L n) rfl htin hS hEnd
      hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hμ n hnN)
  obtain ⟨Us,hUs,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hNspeed
  have hStops : (∀ s∈Icc (0:ℝ) S,∀ i,∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.ball (centers ν i s) r →ν i s x=0) ∧
      (∀ s∈Icc (0:ℝ) S,(∑ i,variance (ν i s))≤8*(Ca+Cinit)*η^2) ∧
      (∀ s∈Icc (0:ℝ) S,Metric.infDist (Yc s) Earc≤2*δa):=by
    by_cases hSp : 0<S
    · let K:=fun i=>Metric.closedBall (centers ν i 0) R0
      have hMon:=SourceArcStopMonitorsC1.properties hSp hUs hAo hCo hRange.le hNF hUnC hspeed hmod
        ν ν₀ hNtr (fun i=>(hNinitial i).1) (fun i=>(hNinitial i).2) hNp hNm hNjoint
        K (fun i=>isCompact_closedBall _ _) hInitCarrier Earc
      let μc:=fun i=>SourceInitialRearrangement.compactRepresentative (K i) (ν₀ i)
      let F:=IntervalContinuousFlow.forward S un
      let σ:=SourceSupportRadiusContinuity.rawRadius μc F (centers ν)
      let Vsum:=fun s=>∑ i,variance (ν i s)
      let D:=fun s=>Metric.infDist (Yc s) Earc
      let Kv:=8*(Ca+Cinit)*η^2
      have hKv : 0<Kv:=by dsimp only [Kv];positivity
      have hRadC : ContinuousOn σ (Icc (0:ℝ) S):=hMon.2.2.2.1
      have hRadIff (s:ℝ) (hs:s∈Icc (0:ℝ) S) (R:ℝ) (hR:0≤R):=
        hMon.2.2.2.2.1 s hs R hR
      have hVC : ContinuousOn Vsum (Icc (0:ℝ) S):=hMon.2.2.2.2.2.2.1
      have hDC : ContinuousOn D (Icc (0:ℝ) S):=hMon.2.2.2.2.2.2.2.2
      let M:=fun s=>max (σ s/r) (max (Vsum s/Kv) (D s/(2*δa)))
      have hMC : ContinuousOn M (Icc (0:ℝ) S):=
        (hRadC.div_const r).sup ((hVC.div_const Kv).sup (hDC.div_const (2*δa)))
      have hM0 : M 0<1:=by
        apply max_lt_iff.mpr
        refine ⟨(div_lt_one hr).mpr ?_,max_lt_iff.mpr ⟨(div_lt_one hKv).mpr hVar0,
          (div_lt_one (by positivity : 0<2*δa)).mpr hDist0⟩⟩
        exact ((hRadIff 0 ⟨le_rfl,hS⟩ R0 hR0).mpr hInitCarrier0).trans_lt
          (hR0small.trans (by linarith only [hr]))
      have hNoStop : ∀ s∈Icc (0:ℝ) S,M s<1:=
        ContinuousSupportStop.lt_of_stopped_improvement hS zero_lt_one hMC hM0 (by
          intro σt hσt hBefore
          have hσC : σt∈Icc (0:ℝ) S:=⟨hσt.1.le,hσt.2⟩
          have hSub : Icc (0:ℝ) σt⊆Icc 0 S:=Icc_subset_Icc le_rfl hσt.2
          have hParts (s:ℝ) (hs:s∈Icc (0:ℝ) σt) : σ s≤r ∧ Vsum s≤Kv ∧ D s≤2*δa:=by
            have hh:=hBefore s hs
            exact ⟨(div_le_one hr).mp ((le_max_left _ _).trans hh),
              (div_le_one hKv).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hh)),
              (div_le_one (by positivity : 0<2*δa)).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hh))⟩
          have hsupp (s:ℝ) (hs:s∈Icc (0:ℝ) σt) (i:Fin 4):=
            open_carrier_of_closed (((hRadIff s (hSub hs) r hr.le).mp (hParts s hs).1) i)
          have hOut:=(hApply σt hσC) hsupp (fun s hs=>(hParts s hs).2.1) (fun s hs=>(hParts s hs).2.2)
          have hRadius : σ σt≤r/2:=by
            apply (hRadIff σt hσC (r/2) (half_pos hr).le).mpr
            intro i
            have hCarrier:=(hOut.2.2.2.1.1 σt ⟨hσt.1.le,le_rfl⟩ i).2.2.2.2.2.2.1
            have hR:=(hOut.2.2.2.2.2.1 σt ⟨hσt.1.le,le_rfl⟩).le
            filter_upwards [hCarrier] with x hx
            exact fun hn=>hx (fun hm=>hn (Metric.closedBall_subset_closedBall hR hm))
          have hV : Vsum σt≤Kv/2:=by
            have hh:=hOut.2.2.2.2.1 σt ⟨hσt.1.le,le_rfl⟩
            dsimp only [Kv,Vsum]
            nlinarith only [hh,mul_nonneg (show 0≤Cinit by linarith) (sq_nonneg η)]
          have hD : D σt≤δa/2:=hArcImprovement σt hσC
            (hOut.2.2.2.2.2.2 θentry hθentry σt ⟨hσt.1.le,le_rfl⟩).2
          apply max_le
          · exact (div_le_iff₀ hr).mpr (by linarith only [hRadius])
          · apply max_le
            · exact (div_le_iff₀ hKv).mpr (by linarith only [hV])
            · exact (div_le_iff₀ (by positivity : 0<2*δa)).mpr (by linarith only [hD,hδa]))
      refine ⟨?_,?_,?_⟩
      · intro s hs i
        apply open_carrier_of_closed
        apply ((hRadIff s hs r hr.le).mp ?_) i
        exact ((div_lt_one hr).mp ((le_max_left _ _).trans_lt (hNoStop s hs))).le
      · intro s hs
        exact ((div_lt_one hKv).mp ((le_max_left _ _).trans_lt
          ((le_max_right _ _).trans_lt (hNoStop s hs)))).le
      · intro s hs
        exact ((div_lt_one (by positivity : 0<2*δa)).mp ((le_max_right _ _).trans_lt
          ((le_max_right _ _).trans_lt (hNoStop s hs)))).le
    · have hS0 : S=0:=le_antisymm (le_of_not_gt hSp) hS
      have hEq (s:ℝ) (hs:s∈Icc (0:ℝ) S) : s=0:=by rw [hS0] at hs;exact le_antisymm hs.2 hs.1
      refine ⟨?_,?_,?_⟩
      · intro s hs i
        rw [hEq s hs]
        apply open_carrier_of_closed
        filter_upwards [hInitCarrier0 i] with x hx
        exact fun hn=>hx (fun hm=>hn (Metric.closedBall_subset_closedBall
          (hR0small.le.trans (by linarith only [hr])) hm))
      · intro s hs
        rw [hEq s hs];exact hVar0.le
      · intro s hs
        rw [hEq s hs];exact hDist0.le
  have hOut:=(hApply S ⟨hS,le_rfl⟩) hStops.1 hStops.2.1 hStops.2.2
  refine ⟨hOut.1,hOut.2.1,hOut.2.2.1,hOut.2.2.2.1,hOut.2.2.2.2.1,hOut.2.2.2.2.2.1,?_,hOut.2.2.2.2.2.2⟩
  intro s hs
  exact hArcImprovement s hs (hOut.2.2.2.2.2.2 θentry hθentry s hs).2

end EulerLean.Patch.HierarchySourceArcContinuationC1
