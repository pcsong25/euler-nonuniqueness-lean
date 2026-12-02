import EulerLean.Patch.HierarchySourcePhaseRateC1
import EulerLean.Patch.CanonicalSourceCommonPhaseC1
import EulerLean.Patch.SourceCommonPhaseReconstruction
import EulerLean.Patch.SourceQuietChartPaths

/-!
# Genuine hierarchy source phase from physical time zero

Original canonical transport constructs one real phase on the physical
prefix before the native affine clock transfers its full initial age.
The SAME universal local-phase capability supplies the actual rate error,
including pre-entry times, by a true zero-start application. All source-box
and current query geometry stays honest; no supplied phase or phase ODE.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceGlobalPhaseC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

/-- Transparent OUTPUT: a genuine physical-zero lift and its entire native pre-entry interval. -/
def GlobalPhaseData (q L δ tin S C : ℝ) (n N : ℕ)
    (Ω : ℝ→Plane→ℝ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let H := tin+τ*S
  let s0 := tin/τ
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun s j=>centers ν j s
  let γ := fun s=>CenteredChart.axesCLM (y s)
  let ρ := fun t j=>CanonicalSpatialRescaling.density d 1 (μ n j t)
  let γp := fun t=>CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (ρ t j))
  (∀t∈Icc (0:ℝ) H,∀j,
    Integrable (fun x:Plane=>μ n j t x • x) volume ∧
    Integrable (fun x:Plane=>ρ t j x • x) volume ∧
    CorrectedEnergyStatic.center (ρ t j)=d⁻¹ • centroid (μ n j) t) ∧
  AbsolutelyContinuousOnInterval γp 0 H ∧ ContDiffOn ℝ 1 γp (Ioo 0 H) ∧
  ∃Φ:ℝ→ℝ,AbsolutelyContinuousOnInterval Φ 0 H ∧ ContinuousOn Φ (Icc 0 H) ∧
    Φ 0=Complex.arg (γp 0).1.1-SourceCommonPhasePaths.relativePhase (γp 0).1/2 ∧
    ContDiffOn ℝ 1 Φ (Ioo 0 H) ∧
    (∀t∈Icc (0:ℝ) H,
      (γp t).1.1=(‖(γp t).1.1‖:ℂ)*Reconstruction.phase (Φ t+SourceCommonPhasePaths.relativePhase (γp t).1/2) ∧
      (γp t).1.2=(‖(γp t).1.2‖:ℂ)*Reconstruction.phase (Φ t-SourceCommonPhasePaths.relativePhase (γp t).1/2)) ∧
    (∀t∈Ioo (0:ℝ) H,HasDerivAt Φ
      (((deriv (fun u=>(γp u).1.1) t/(γp t).1.1).im+
        (deriv (fun u=>(γp u).1.2) t/(γp t).1.2).im)/2) t) ∧
    let Θ:=fun s=>Φ (time tin τ s)
    AbsolutelyContinuousOnInterval Θ (-s0) S ∧ ContinuousOn Θ (Icc (-s0) S) ∧
    Θ (-s0)=Φ 0 ∧ ContDiffOn ℝ 1 Θ (Ioo (-s0) S) ∧
    (∀s∈Icc (-s0) S,
      (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (Θ s+SourceCommonPhasePaths.relativePhase (γ s).1/2) ∧
      (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (Θ s-SourceCommonPhasePaths.relativePhase (γ s).1/2)) ∧
    (∀s∈Icc (-s0) S,γ s=FullChartSmooth.inverseTuple
      ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
        ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))) ∧
    (∀s∈Ioo (-s0) S,HasDerivAt Θ
      (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
        (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s) ∧
    ∀s∈Ioo (-s0) S,∀Z:Plane,
      (∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
        x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j (time tin τ s) x=0)→
      (∀j,centers (μ n) j (time tin τ s)∈Metric.closedBall
        (Z+(Scales.R L n:Plane)) (δ*Scales.R L n))→
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν j s) r→ν j s x=0)→
      (∀i j,j≠i→ell≤‖centers ν i s-centers ν j s‖)→
      |deriv Θ s-coordinatePhaseRate
        (Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
          ActualSaddle.V (γ s).1.1 (γ s).1.2)|≤
        C*(‖(γ s).2‖^2+τ*Scales.h L^Scales.beta q+
          (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
            (∑j,CorrectedEnergyStatic.variance (ν j s)))

theorem exists_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    (∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ θ₀ : ℝ, ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt y (fun j => centroidRate (ν j) un s) s ∧
      ∃ v : FullChartSmooth.Parameters,
        HasDerivAt (fun z => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s ∧
        ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖ ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) ∧
        HasDerivAt (fun z => ForwardChart.meanAngle θ₀
          (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2) v.2.1 s ∧
        |v.2.1-coordinatePhaseRate p.1| ≤
          C*(‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s)))) ∧
    (0<tin+τ*S→
      (∀t∈Icc (0:ℝ) (tin+τ*S),CenteredChart.axesCLM
        (fun j=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density d 1 (μ n j t)))∈
          SourceQuietChartClosure.sourceBox)→
      GlobalPhaseData q L δ tin S C n N Ω μ) := by
  obtain ⟨C,hC,hPhase⟩ := HierarchySourcePhaseRateC1.exists_bound
  refine ⟨C,hC,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  refine ⟨hPhase hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ,?_⟩
  intro hH hBox
  dsimp only [GlobalPhaseData]
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let H := tin+τ*S
  let s0 := tin/τ
  let ρ := fun t j=>CanonicalSpatialRescaling.density d 1 (μ n j t)
  let γp := fun t=>CenteredChart.axesCLM (fun j=>CorrectedEnergyStatic.center (ρ t j))
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let γ := fun s=>CenteredChart.axesCLM (fun j=>centers ν j s)
  have hd : 0<d := Scales.d_pos q L n
  have hτ : 0<τ := Scales.tau_pos q L n
  have hStart : time tin τ (-s0)=0 := by
    dsimp only [time,s0]
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
  have hTime (s:ℝ) (hs:s∈Icc (-s0) S) : time tin τ s∈Icc (0:ℝ) H := by
    constructor
    · rw [←hStart]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.1 hτ.le)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
  have hTimeO (s:ℝ) (hs:s∈Ioo (-s0) S) : time tin τ s∈Ioo (0:ℝ) H := by
    constructor
    · rw [←hStart]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.1 hτ)
    · exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)
  have hEq (s:ℝ) : γ s=γp (time tin τ s) := rfl
  obtain ⟨hMom,hγAC,hγD,Φ,hΦAC,hΦC,hΦ0,hΦD,hPolar,hΦJet⟩ :=
    CanonicalSourceCommonPhaseC1.source_data hT hd (by norm_num : (0:ℝ)<1) hH
      (tin:=0) (by norm_num) (by simpa only [zero_add,one_mul] using hEnd)
      hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN)
      (hc n hnN) (hμ n hnN) (by simpa only [time,zero_add,one_mul] using hBox)
  simp only [time,zero_add,one_mul] at hMom hγAC hγD hΦ0 hPolar hΦJet
  change (∀t∈Icc (0:ℝ) H,∀j,_) at hMom
  change AbsolutelyContinuousOnInterval γp 0 H at hγAC
  change ContDiffOn ℝ 1 γp (Ioo 0 H) at hγD
  let Θ := fun s=>Φ (time tin τ s)
  have hShift : AbsolutelyContinuousOnInterval (fun u=>Φ (tin+u)) (-tin) (τ*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_neg_cancel] using hΦAC
  have hΘAC : AbsolutelyContinuousOnInterval Θ (-s0) S := by
    apply ACTimeScaling.precomp_positive_mul (f:=fun u=>Φ (tin+u)) (a:=-s0) (b:=S) hτ
    have he : τ*(-s0)=-tin := by
      dsimp only [s0]
      rw [mul_neg,mul_div_cancel₀ _ hτ.ne']
    simpa only [he] using hShift
  have hOrder : -s0≤S := (neg_nonpos.mpr (div_nonneg htin hτ.le)).trans hS
  have hΘC : ContinuousOn Θ (Icc (-s0) S) := by simpa only [uIcc_of_le hOrder] using hΘAC.continuousOn
  have hClock : ContDiff ℝ 1 (time tin τ) := by unfold time;fun_prop
  have hΘD : ContDiffOn ℝ 1 Θ (Ioo (-s0) S) := hΦD.comp hClock.contDiffOn hTimeO
  have hγDnative : ContDiffOn ℝ 1 γ (Ioo (-s0) S) := hγD.comp hClock.contDiffOn hTimeO
  have hPolarN (s:ℝ) (hs:s∈Icc (-s0) S) := hPolar _ (hTime s hs)
  have hChart (s:ℝ) (hs:s∈Icc (-s0) S) : γ s=FullChartSmooth.inverseTuple
      ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
        ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2)) := by
    obtain ⟨a,ha⟩ := SourceQuietChartClosure.physical_anchor (hBox _ (hTime s hs))
    exact (SourceCommonPhaseReconstruction.inverseTuple_of_polars (Θ s) ha.1 ha.2.1
      (hPolarN s hs).1 (hPolarN s hs).2).symm
  have hΘJet (s:ℝ) (hs:s∈Ioo (-s0) S) : HasDerivAt Θ
      (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
        (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s := by
    have hz := (((hγD.fst.fst.contDiffAt (isOpen_Ioo.mem_nhds (hTimeO s hs))).differentiableAt (by norm_num)).hasDerivAt.scomp s
      (((hasDerivAt_id s).const_mul τ).const_add tin))
    have hw := (((hγD.fst.snd.contDiffAt (isOpen_Ioo.mem_nhds (hTimeO s hs))).differentiableAt (by norm_num)).hasDerivAt.scomp s
      (((hasDerivAt_id s).const_mul τ).const_add tin))
    have hh := (hΦJet _ (hTimeO s hs)).scomp s (((hasDerivAt_id s).const_mul τ).const_add tin)
    change HasDerivAt (fun u=>(γ u).1.1)
      ((τ*1) • deriv (fun u=>(γp u).1.1) (time tin τ s)) s at hz
    change HasDerivAt (fun u=>(γ u).1.2)
      ((τ*1) • deriv (fun u=>(γp u).1.2) (time tin τ s)) s at hw
    apply hh.congr_deriv
    rw [hz.deriv,hw.deriv]
    simp only [smul_eq_mul,Complex.real_smul,mul_div_assoc,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_one]
    dsimp only [γp,ρ,γ,ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers]
    ring
  refine ⟨hMom,hγAC,hγD,Φ,hΦAC,hΦC,hΦ0,hΦD,hPolar,hΦJet,
    hΘAC,hΘC,?_,hΘD,hPolarN,hChart,hΘJet,?_⟩
  · change Φ (time tin τ (-s0))=Φ 0
    rw [hStart]
  · intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep
    let p : FullChartSmooth.Parameters :=
      ((Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
        ActualSaddle.V (γ s).1.1 (γ s).1.2),(Θ s,(γ s).2))
    have hsC := Ioo_subset_Icc_self hs
    obtain ⟨hUEq,hVEq,hA,hUU,hVV,hξ0,_⟩ :=
      SourceQuietChartPaths.coordinates (hBox _ (hTime s hsC))
    rw [hUEq] at hUU
    rw [hVEq] at hVV
    change |Intrinsic.A (γ s).1.1 (γ s).1.2-1|≤1/16 at hA
    change |ActualSaddle.U (γ s).1.1 (γ s).1.2|≤1/16 at hUU
    change |ActualSaddle.V (γ s).1.1 (γ s).1.2|≤1/16 at hVV
    have hp : p.1∈smallSaddleBox := by
      change (Intrinsic.A (γ s).1.1 (γ s).1.2,ActualSaddle.U (γ s).1.1 (γ s).1.2,
        ActualSaddle.V (γ s).1.1 (γ s).1.2)∈smallSaddleBox
      refine ⟨?_,?_,?_⟩ <;> constructor <;>
        linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,
          (abs_le.mp hUU).1,(abs_le.mp hUU).2,(abs_le.mp hVV).1,(abs_le.mp hVV).2]
    have hξ : ‖p.2.2‖≤1/16 := hξ0
    have hU : 0<s0+S := by
      have he : τ*(s0+S)=H := by dsimp only [s0,H];rw [mul_add,mul_div_cancel₀ _ hτ.ne']
      exact pos_of_mul_pos_right (he.symm ▸ hH) hτ.le
    let ν0 := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let y0 := fun u j=>centers ν0 j u
    have hTimeShift (z:ℝ) : time 0 τ (z+s0)=time tin τ z := by
      dsimp only [time,s0]
      rw [zero_add,mul_add,mul_div_cancel₀ _ hτ.ne',add_comm]
    have hνShift (z:ℝ) (j:Fin 4) : ν0 j (z+s0)=ν j z := by
      change CanonicalSpatialRescaling.density d 1 (μ n j (time 0 τ (z+s0)))=_
      rw [hTimeShift]
      rfl
    have hγShift (z:ℝ) : CenteredChart.axesCLM (y0 (z+s0))=γ z := by
      apply congrArg CenteredChart.axesCLM
      funext j
      change CorrectedEnergyStatic.center (ν0 j (z+s0))=_
      rw [hνShift]
      rfl
    have hu : s+s0∈Ioo (0:ℝ) (s0+S) := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
    have hEnd0 : 0+τ*(s0+S)≤T := by
      dsimp only [s0]
      rw [zero_add,mul_add,mul_div_cancel₀ _ hτ.ne']
      exact hEnd
    have hTimeShiftRaw (z:ℝ) : time 0 (Scales.tau q L n) (z+s0)=time tin (Scales.tau q L n) z := hTimeShift z
    have hνShiftRaw (z:ℝ) (j:Fin 4) := hνShift z j
    dsimp only [ν0,ν,τ,d] at hνShiftRaw
    have hFixed := hPhase (S:=s0+S) (tin:=0) hT hq hL hScale hδ hδmax hnN hU.le
      (by norm_num) hEnd0 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    obtain ⟨hVar,hY,v,hJet,hBound,hLocal,hScalar⟩ := hFixed (s+s0) hu Z
      (by simpa only [hTimeShiftRaw] using hcarrier) (by simpa only [hTimeShiftRaw] using hCenters)
      r ell hr hell hrl hMargin
      (by simpa only [ClusterCorrectedTransport.centers,hνShiftRaw] using hsupp) (by simpa only [ClusterCorrectedTransport.centers,hνShiftRaw] using hsep)
      (Θ s) p hp (by simp only [p,sub_self,abs_zero];positivity) hξ
      ((hγShift s).trans (hChart s hsC))
    have hLocalNative : HasDerivAt (fun z=>ForwardChart.meanAngle (Θ s)
        (γ z).1.1 (γ z).1.2) v.2.1 s := by
      have hh := hLocal.scomp s ((hasDerivAt_id s).add_const s0)
      have hh' : HasDerivAt (fun z=>ForwardChart.meanAngle (Θ s)
          (CenteredChart.axesCLM (y0 (z+s0))).1.1 (CenteredChart.axesCLM (y0 (z+s0))).1.2) v.2.1 s := by
        simpa only [Function.comp_def,id_eq,one_smul] using! hh
      simpa only [hγShift] using! hh'
    have hPhys : γ s∈LocalChart.physicalDomain (Θ s) := by
      rw [hChart s hsC]
      exact LocalChart.inverseTuple_mem_physicalDomain (Θ s) p
        (LocalChart.source_box_mem_parameterDomain (Θ s) p hp (by simp only [p,sub_self,abs_zero];positivity))
    have hDom := LocalChart.physical_subset_forwardDomain (Θ s) hPhys
    have hz := ((hγDnative.fst.fst.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have hw := ((hγDnative.fst.snd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have hAvg := ((ForwardChart.hasDerivAt_normalizedAngle hz hDom.2.1).add
      (ForwardChart.hasDerivAt_normalizedAngle hw hDom.2.2)).div_const 2
    have hEqD : v.2.1=deriv Θ s :=
      (hLocalNative.unique hAvg).trans (hΘJet s hs).deriv.symm
    rw [←hEqD]
    have hVAt : ClusterVarianceDynamics.exteriorField strength ν0
        (velocity 0 τ d (fun t=>canonicalVelocity (Ω t))) (s+s0)=
        ClusterVarianceDynamics.exteriorField strength ν
          (velocity tin τ d (fun t=>canonicalVelocity (Ω t))) s := by
      funext x
      simp only [ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity,
        velocity,hTimeShift,hνShift]
    have hHN : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν0)
        (ClusterVarianceDynamics.exteriorField strength ν0 (velocity 0 τ d (fun t=>canonicalVelocity (Ω t)))) (s+s0)=
        SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν)
        (ClusterVarianceDynamics.exteriorField strength ν (velocity tin τ d (fun t=>canonicalVelocity (Ω t)))) s := by
      simp only [SourceExteriorNormIdentification.hessianNorm,MaterialStreamHessian.spatialHessian,
        MaterialStreamHessian.spatialJacobian,SourceExteriorNormIdentification.neighborhood,
        Function.uncurry_apply_pair,hVAt,ClusterCorrectedTransport.centers,hνShift]
    dsimp only [ν0,ν,τ,d] at hHN
    simpa only [p,hHN,hνShiftRaw] using hScalar

end EulerLean.Patch.HierarchySourceGlobalPhaseC1
