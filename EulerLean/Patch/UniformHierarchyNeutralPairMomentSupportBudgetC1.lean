import EulerLean.Patch.HierarchyOutgoingPairLiteralCostC1
import EulerLean.Patch.CanonicalPairNativeSourceNormsC1
import EulerLean.Patch.CanonicalPairNativeSpatialUniformBoundC1
import EulerLean.Patch.SourceInheritedInitialConcentration
import EulerLean.Patch.SourceRestartedNormalizedTransportC1
import EulerLean.Patch.UniformEssentialInitialMomentSupportBudgetC1
import EulerLean.Scales.UniformMargins
import EulerLean.Patch.SourceOutgoingQueryGapsC1
import EulerLean.Scales.OutgoingPairConcentrationCostSmall

/-!
# Actual hierarchy moment and support with one matching potential

Source PDF23,25,80--81. Fixed technical/common radii precede every
scale, cutoff, history and entry. Genuine preceding physical weighted
variance, moment24 and polynomial support feed the SAME full-age native
probabilities. Actual fields/native norms/cost precede ONE AE full
factory call. Its SAME P gives variance, moment24, polynomial support
and strict half-improvement of the supplied CLOSED common support stop.
No current coefficient, P, energy/variance/moment law or budget is input;
no endpoint time jet, new L/phase/age or simultaneous nonexit is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformHierarchyNeutralPairMomentSupportBudgetHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem selected_upper (b:Vortex.ConfigurationField.Configuration)
    (P:Finset (Fin 4)) (e:Fin 2≃P) (hP:P={0,2}∨P={1,3})
    (hFirst:‖Vortex.GeneralPairs.d₁ b‖≤2) (hSecond:‖Vortex.GeneralPairs.d₂ b‖≤2):
    ‖b (e 0)-b (e 1)‖≤2:=by
  rcases hP with hP|hP
  · have h0:((e 0):Fin 4)=0∨((e 0):Fin 4)=2:=by simpa only [hP,Finset.mem_insert,Finset.mem_singleton] using (e 0).property
    have h1:((e 1):Fin 4)=0∨((e 1):Fin 4)=2:=by simpa only [hP,Finset.mem_insert,Finset.mem_singleton] using (e 1).property
    rcases h0 with h0|h0 <;>rcases h1 with h1|h1 <;>rw [h0,h1]
    · simp only [sub_self,norm_zero];norm_num
    · exact hFirst
    · simpa only [Vortex.GeneralPairs.d₁,norm_sub_rev] using hFirst
    · simp only [sub_self,norm_zero];norm_num
  · have h0:((e 0):Fin 4)=1∨((e 0):Fin 4)=3:=by simpa only [hP,Finset.mem_insert,Finset.mem_singleton] using (e 0).property
    have h1:((e 1):Fin 4)=1∨((e 1):Fin 4)=3:=by simpa only [hP,Finset.mem_insert,Finset.mem_singleton] using (e 1).property
    rcases h0 with h0|h0 <;>rcases h1 with h1|h1 <;>rw [h0,h1]
    · simp only [sub_self,norm_zero];norm_num
    · exact hSecond
    · simpa only [Vortex.GeneralPairs.d₂,norm_sub_rev] using hSecond
    · simp only [sub_self,norm_zero];norm_num

theorem uniform_budget {rn ap : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) :
    ∃ δPair>0, δPair≤1 ∧ ∀ (Cinit:ℝ),0≤Cinit →
      ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ {T q L δ c s ellCenter ell₀ K S:ℝ} {n N:ℕ}
    (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    (_hcGap:0<c) (_hc1:c≤1) (_hmargin:3*(Scales.d q L n*rn)+s<ellCenter)
    (_hnN:n≤N) (_hrmax:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (_hε:∀j,|ε j|=1) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (_hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (_hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (_hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (_hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPoint:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈P.erase i,
      c*Scales.d q L n≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (_hPatch:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (_hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (tin:ℝ) (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (e:Fin 2≃P) (_hP:P={0,2}∨P={1,3}) (_hell₀:0<ell₀)
    (_hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (_hK:1≤K) (D:ℝ→ℝ) (_hD:ContinuousOn D (Icc (0:ℝ) S))
    (_hLower:∀σ∈Icc (0:ℝ) S,c*(K+σ)≤D σ)
    (_hD4:∀σ∈Ioo (0:ℝ) S,4≤D σ)
    (_hCore:∀σ∈Ioo (0:ℝ) S,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*rn)→μ n j (time tin (Scales.tau q L n) σ) y=0)
    (_hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D σ≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖Vortex.GeneralPairs.d₂ BN‖ ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2)
    (_hSigns:∀i,ε (e i)=NeutralPairCentroidDynamics.strengths i)
    (b₀:Fin 2→Plane)
    (_hDisk:∀i,μ₀ n (e i)=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (_hEntry:∀i:Fin 2,variance (μ n (e i) tin)+(Scales.d q L n)^2*
      deficit (Scales.a q L n) (μ n (e i) tin)≤Cinit*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 2,(∫x:Plane,μ n (e i) tin x*‖x-centroid (μ n (e i)) tin‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 2,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n (e i)) tin)
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
      μ n (e i) tin x=0)
    (_hStopped:∀σ∈Icc (0:ℝ) S,∀i:Fin 2,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n (e i)) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*Rpair)→μ n (e i) (time tin (Scales.tau q L n) σ) x=0)
    (_hEta:Scales.eta q L n<ηPair)
    (_hCost:Scales.OutgoingPairConcentrationCostSmall.cost q L ap c K≤δPair),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    ∃(Ppotential:ℝ×Plane→ℝ) (Bspace:Set Plane),
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair
        (Scales.eta q L n) S (tin/τ) ν un Ppotential Bspace := by
  have hrTech:0<3*rn/4:=by positivity
  have hell:0<ap/2:=by positivity
  have hTech:3*rn/4≤(ap/2)/16:=by linarith only [hrnmax,hap]
  obtain ⟨δPair,hδP,hδP1,hAll⟩ :=
    UniformEssentialInitialMomentSupportBudgetHelper.uniform_budget (ellPlus:=2)
      hrTech hell hTech (by norm_num:(0:ℝ)≤2) (by norm_num:(0:ℝ)≤66)
  refine ⟨δPair,hδP,hδP1,?_⟩
  intro Cinit hCinit
  obtain ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hGiven⟩ := hAll Cinit hCinit
  refine ⟨Rpair,hR,hRr,hRl,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro T q L δ c s ellCenter ell₀ K S n N hT hT1 hq hL hScale hδ hδmax hcGap hc1
    hmargin hnN hrmax ε hε P Z hZ Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ hcarrier hPoint hPatch hSameRemote hlocal hsep
    tin htin hS hEnd e hP hell₀ hPair hMargin hK D hD hLower hD4 hCore hOutgoing hSigns
    b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEta hCost
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
  let ν₀:=fun i:Fin 2=>CanonicalSpatialRescaling.density d 1 (μ n (e i) tin)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strengths ν un
  let b:=ClusterCorrectedTransport.centers ν
  let A:=NeutralPairSourceNorms.spatialNorm rn b Vn
  let B:=NeutralPairSourceNorms.materialNorm rn b Vn
  let H:=NeutralPairSourceNorms.hessianNorm rn b Vn
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hrSmall:rn≤min (1/4) (ap/8):=by
    apply le_min
    · linarith only [hrnmax,hapmax]
    · linarith only [hrnmax,hap]
  have hTime (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):time tin τ σ∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have htinT:tin∈Icc (0:ℝ) T:=by simpa only [time,mul_zero,add_zero] using hTime 0 ⟨le_rfl,hS.le⟩
  have hRN:(d*rn)/d=rn:=mul_div_cancel_left₀ rn hd.ne'
  have hNF:=SourceRestartedNormalizedTransportC1.source_data (τ:=τ) hd (Scales.Gamma_pos q L n) rfl
    htin hS.le hEnd hflow hΩtr hΩ1 hΩTop (fun i:Fin 2=>μ n (e i)) (fun i:Fin 2=>μ₀ n (e i))
    (fun i=>htr n hnN (e i)) (fun i=>h1 n hnN (e i)) (fun i=>hTop n hnN (e i))
    (fun i=>hμ n hnN (e i))
  obtain ⟨hNflow,hNcan,hNtotal,hNtr,hNμ,hNtotalLp,hNtagLp,hNrows,hNVC,
    U,hU,Ao,hAo,Co,hCo,hRange,hSpeed,hMod⟩:=hNF
  change ContinuousOn (Function.uncurry un) (Icc (0:ℝ) S×ˢuniv) at hNVC
  have hCoreScale:Scales.a q L n/d=Scales.eta q L n:=by
    dsimp only [Scales.a]
    exact mul_div_cancel_left₀ _ hd.ne'
  have hInherit (i:Fin 2):=SourceInheritedInitialConcentration.at_time hd (Scales.a_pos q L n) hCinit hτ
    hflow (htr n hnN (e i)) (hDisk i) tin htinT
    (by simpa only [hCoreScale,TransportMoment.centroid,CorrectedEnergyStatic.center,d,τ] using hEntrySupport i) (hEntry i)
    (by simpa only [hCoreScale,TransportMoment.centroid,CorrectedEnergyStatic.center,d,τ] using hEntry24 i)
  simp only [hCoreScale] at hInherit
  choose hPreN hRearrMeas hRearr hAllLp hposN hheightN hmassN hFP hFN hC0 hVP hVN
    h24P h24N hLP hLN hDE hVN0 hInitN h24N0 hInit24N hInitSupportN using hInherit
  have h1N (i:Fin 2):MemLp (ν₀ i) 1 volume:=hAllLp i 1
  have hTopN (i:Fin 2):MemLp (ν₀ i) ⊤ volume:=hAllLp i ⊤
  have hAge:tin/τ+S≤(Scales.eta q L n)^(-1/2:ℝ):=by
    calc
      _=(tin+τ*S)/τ:=by rw [add_div,mul_div_cancel_left₀ S hτ.ne']
      _≤1/τ:=div_le_div_of_nonneg_right (hEnd.trans hT1) hτ.le
      _≤_:=Scales.inv_tau_le_eta_neg_half hq ((Real.log_nonneg (by norm_num:(1:ℝ)≤8)).trans hL) n
  have hReg:=CanonicalPairLiteralRegularityC1.source_data hT hL hδ.le hδmax
    (mul_pos hd hrn) hmargin hnN hrmax ε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit
    h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep e hSigns tin S htin hS.le hEnd
  dsimp only at hReg
  rw [hRN] at hReg
  have hProps:=CanonicalPairNativeSourceNormsC1.source_data hT hL hδ.le hδmax
    (mul_pos hd hrn) hmargin hnN hrmax ε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit
    h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep e hSigns hell₀ hPair tin S htin hS.le hEnd
  dsimp only at hProps
  rw [hRN] at hProps
  have hCenters:=hProps.1
  rcases hProps.2 with ⟨hb,hAC,hHC,hBC,hAAE,hBAE,hHAE,hAi,hHi,hH2i,hNonneg,hSpatial,hMaterial⟩
  have hA66:=CanonicalPairNativeSpatialUniformBoundC1.closed_bound hT hq hL hScale hδ hδmax
    hrn hmargin hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    hCS hμ hcarrier hlocal hsep tin htin hS hEnd e hSigns hell₀ hPair hP (le_min_iff.mp hrSmall).1 hMargin D
    hD4 hCore (fun σ hs=>⟨(hOutgoing σ hs).1,(hOutgoing σ hs).2.2.1,(hOutgoing σ hs).2.2.2.2⟩)
  have hActualCost:=HierarchyOutgoingPairLiteralCostC1.cost_bound hT hT1 hq hL hScale hδ hδmax hcGap hc1
    hrn hmargin hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    hCS hμ hcarrier hPoint hPatch hSameRemote hlocal hsep tin htin hS.le hEnd e hP hell₀ hPair
    hap hapmax hrSmall hMargin hK D hD hLower hD4 hCore hOutgoing hSigns
  have hCarrier:∀σ∈Icc (0:ℝ) S,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (ν i) σ) Rpair→ν i σ y=0:=by
    intro σ hs i
    have hh:=SourceProbabilityMoments.carrier hd (hStopped σ hs i)
    have hRad:(d*Rpair)/d=Rpair:=mul_div_cancel_left₀ _ hd.ne'
    rw [hRad,←(hCenters σ hs i).2.2] at hh
    exact hh
  have hSepInterior:∀σ∈Ioo (0:ℝ) S,ap≤‖b 0 σ-b 1 σ‖:=by
    intro σ hs
    let BN:=fun j:Fin 4=>d⁻¹ • centroid (μ n j) (time tin τ σ)
    have hOut:=hOutgoing σ hs
    have hG:=SourceOutgoingQueryGapsC1.scaled_gaps BN hd (hD4 σ hs) hOut.1 hap hapmax
      hOut.2.1 hOut.2.2.1 hOut.2.2.2.1 hOut.2.2.2.2 (r:=0) (by norm_num)
      (by positivity) (0:Plane)
    have he01:(e 0:Fin 4)≠(e 1:Fin 4):=by
      intro he
      have hsub:e 0=e 1:=Subtype.ext he
      exact (by decide:(0:Fin 2)≠1) (e.injective hsub)
    have hGap:=hG.1 (e 0) (e 1) he01
    have hPoint (i:Fin 2):(0:Plane)+d • BN (e i)=d • b i σ:=by
      have hc:b i σ=BN (e i):=(hCenters σ (Ioo_subset_Icc_self hs) i).2.2
      rw [hc,zero_add]
    rw [hPoint 0,hPoint 1,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le] at hGap
    exact (mul_le_mul_iff_right₀ hd).mp (by simpa only [mul_comm d] using hGap)
  have hSep:∀σ∈Icc (0:ℝ) S,ap/2≤‖separation ν σ‖:=by
    intro σ hs
    have hC:ContinuousOn (fun a=>‖b 0 a-b 1 a‖) (Icc (0:ℝ) S):=((hb 0).2.sub (hb 1).2).norm
    have hh:ap≤‖b 0 σ-b 1 σ‖:=le_on_closure hSepInterior continuousOn_const
      (by simpa only [closure_Ioo hS.ne] using hC)
      (by simpa only [closure_Ioo hS.ne] using hs)
    exact (by linarith only [hap]:ap/2≤ap).trans hh
  have hUpperInterior:∀σ∈Ioo (0:ℝ) S,‖b 0 σ-b 1 σ‖≤2:=by
    intro σ hs
    let BN:=fun j:Fin 4=>d⁻¹ • centroid (μ n j) (time tin τ σ)
    have hOut:=hOutgoing σ hs
    have h0:b 0 σ=BN (e 0):=(hCenters σ (Ioo_subset_Icc_self hs) 0).2.2
    have h1:b 1 σ=BN (e 1):=(hCenters σ (Ioo_subset_Icc_self hs) 1).2.2
    rw [h0,h1]
    exact selected_upper BN P e hP hOut.2.2.1 hOut.2.2.2.2
  have hUpper:∀σ∈Icc (0:ℝ) S,‖separation ν σ‖≤2*(2:ℝ):=by
    intro σ hs
    have hC:ContinuousOn (fun a=>‖b 0 a-b 1 a‖) (Icc (0:ℝ) S):=((hb 0).2.sub (hb 1).2).norm
    have hh:‖b 0 σ-b 1 σ‖≤2:=le_on_closure hUpperInterior
      (by simpa only [closure_Ioo hS.ne] using hC) continuousOn_const
      (by simpa only [closure_Ioo hS.ne] using hs)
    exact hh.trans (by norm_num)
  have hClosed (i:Fin 2):{p:ℝ×Plane|p.1∈Icc (0:ℝ) S ∧ p.2∈Metric.ball (b i p.1) (4*(3*rn/4))}⊆
      {p:ℝ×Plane|p.1∈Icc (0:ℝ) S ∧ p.2∈Metric.closedBall (b i p.1) (3*rn)}:=by
    intro p hp
    have hEq:4*(3*rn/4)=3*rn:=by ring
    rw [hEq] at hp
    exact ⟨hp.1,Metric.ball_subset_closedBall hp.2⟩
  have hInterior (i:Fin 2):{p:ℝ×Plane|p.1∈Ioo (0:ℝ) S ∧ p.2∈Metric.ball (b i p.1) (3*(3*rn/4))}⊆
      {p:ℝ×Plane|p.1∈Ioo (0:ℝ) S}∩(point tin τ d) ⁻¹' CanonicalPairCompanionMaterialC1.domain T (3*(d*rn)) (μ n) P:=by
    intro p hp
    apply hReg.2.2.2.2.2.2 p.1 hp.1 i p.2
    exact Metric.ball_subset_ball (by linarith only [hrn]) hp.2
  have hTech2:2*(3*rn/4)≤2*rn:=by linarith only [hrn]
  have hResult:=hGiven (Scales.eta_pos q L n) hEta hS (hPreN 0) hAge ν ν₀ hNflow hNtr h1N hTopN hposN
    hheightN hmassN hInitN hInit24N hInitSupportN hNμ hNVC hU hAo hCo hRange.le hSpeed hMod hCarrier hSep hUpper
    (fun i=>(hReg.2.2.1 i).1.mono (hClosed i))
    (fun i a ha=>by
      have hh:4*(3*rn/4)=3*rn:=by ring
      rw [hh]
      exact ((hReg.2.2.1 i).2.2.2 a ha).1)
    (fun i=>(hReg.2.2.1 i).2.1.mono (hClosed i))
    (fun i a ha x hx=>by
      have hh:4*(3*rn/4)=3*rn:=by ring
      rw [hh] at hx
      exact (((hReg.2.2.1 i).2.2.2 a ha).2 x hx).1)
    (fun i=>hReg.2.2.2.2.1.mono (hInterior i))
    (fun i=>hReg.2.2.2.2.2.1.mono (hInterior i))
    A B H hAAE hBAE (fun a ha=>(hNonneg a).1) (fun a ha=>(hNonneg a).2.1)
    (fun a ha=>(hNonneg a).2.2) hA66.2
    (fun a ha i x hx=>by
      change ‖x-b i a‖<2*(3*rn/4) at hx
      have hxN:x∈Metric.closedBall (b i a) (2*rn):=by
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact hx.le.trans hTech2
      exact ((hSpatial a ha).2.2.2.2.2 i x hxN).1)
    (fun a ha i j x hx=>by
      change ‖x-b j a‖<2*(3*rn/4) at hx
      have hxN:x∈Metric.closedBall (b j a) (2*rn):=by
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact hx.le.trans hTech2
      exact (hMaterial a ha).2.2 i j x hxN)
    (fun a ha i x hx=>by
      change ‖x-b i a‖<2*(3*rn/4) at hx
      have hxN:x∈Metric.closedBall (b i a) (2*rn):=by
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact hx.le.trans hTech2
      exact ((hSpatial a ha).2.2.2.2.2 i x hxN).2)
    hHAE (fun a ha=>(hSpatial a ha).2.2.2.2.1)
    hActualCost.2.2.1 (hActualCost.2.2.2.trans hCost)
  exact hResult

end EulerLean.Patch.UniformHierarchyNeutralPairMomentSupportBudgetHelper
