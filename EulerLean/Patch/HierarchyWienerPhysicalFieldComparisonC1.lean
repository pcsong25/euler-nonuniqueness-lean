import EulerLean.Patch.HierarchyWienerComparisonC1
import EulerLean.Patch.WienerEvolutionPhysicalFieldDifference

/-!
# Actual hierarchy graphs control original physical source fields

Source PDF23,26--27,47--48. ONE call to the actual two-history hierarchy
comparison constructs BOTH graphs from the SAME original canonical total
and tag transports. The returned constants precede every scale, cutoff
and history. Its eta threshold is shrunk AFTER its genuine J is chosen,
so the physical profile's numerical cap is derived internally.

The literal source Conclusion is retained. Its actual FULL nonself
translated-gradient discrepancy, including all THREE companions, is
continuous and integrable BEFORE its integral bounds the SAME graph
distance. Genuine physical and normalized first moments precede the
original physical SAME-a profiles and all K/DK/D2K rows and actual jets.
No incoming History, Evolution, graph, profile, comparison, field jet or
relative envelope is assumed. Endpoint separation at a field query is
an explicit honest auxiliary geometry hypothesis. The original clock
and min(T/tau_k,tauStar) remain unchanged; no relative5.22 closure follows.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyWienerPhysicalFieldComparisonC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open scoped ENNReal Topology
local notation "E"=>Space ℤ

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- Literal OUTPUT-only physical rows, jets and all three field orders. -/
def PhysicalComparison {d η H κ Λ : ℝ}
    (μ:Fin 2→ℝ→Plane→ℝ) (G:Fin 2→ℝ→E)
    (t:Icc (0:ℝ) H) (Γ ell:ℝ) (x₁ x₂:Plane) : Prop :=
  let F:=canonicalVelocity (fun y=>Γ*μ 0 t y)
    let K:=canonicalVelocity (fun y=>Γ*μ 1 t y)
    let D:=wienerNorm (κ/2-Λ*t) 1
      (coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)))
    (∀i,Integrable (fun x:Plane=>μ i t x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ i t) y • y) volume ∧
      center (μ i t)=d • center (density d 1 (μ i t))) ∧
    Summable (fun m=>weight (κ/2-Λ*t) 1 m*
      ‖coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)) m‖) ∧
    Integrable (fun y:Plane=>(Γ*μ 0 t y) • kernel (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 1 t y) • kernel (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 0 t y) • KernelGradient.gradient (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 1 t y) • KernelGradient.gradient (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 0 t y) • KernelSecondOperator.secondOperator (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 1 t y) • KernelSecondOperator.secondOperator (x₂-y)) volume ∧
    DifferentiableAt ℝ F x₁ ∧ DifferentiableAt ℝ K x₂ ∧
    DifferentiableAt ℝ (fderiv ℝ F) x₁ ∧ DifferentiableAt ℝ (fderiv ℝ K) x₂ ∧
    ‖F x₁-K x₂‖≤|Γ| *((4/ell^2)*‖(x₁-center (μ 0 t))-(x₂-center (μ 1 t))‖+
      (4224*(d*η)^2/ell^3)*D) ∧
    ‖fderiv ℝ F x₁-fderiv ℝ K x₂‖≤|Γ| *((16/ell^3)*‖(x₁-center (μ 0 t))-(x₂-center (μ 1 t))‖+
      (4224*(d*η)^2/ell^4)*D) ∧
    ‖fderiv ℝ (fderiv ℝ F) x₁-fderiv ℝ (fderiv ℝ K) x₂‖≤
      |Γ| *((96/ell^4)*‖(x₁-center (μ 0 t))-(x₂-center (μ 1 t))‖+
        (8448*(d*η)^2/ell^5)*D)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    let R:=σObs/4
    let Ctotal:=(512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban:=16/cGap
    let M:=7*Ctotal*Ban
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τStar≤κ/4 ∧
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{k:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→(∀b,k≤N b)→Scales.eta q L k<η₀→
      ∀(ε:Fin 4→ℝ),(∀j,|ε j|=1)→∀(i:Fin 4),
      ∀{Ω:Fin 2→ℝ→Plane→ℝ}{Ω₀:Fin 2→Plane→ℝ}
        {X Y:Fin 2→ℝ→Plane→Plane},
      (∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))→
      (∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))→
      (∀b,MemLp (Ω₀ b) 1 volume)→(∀b,MemLp (Ω₀ b) ⊤ volume)→
      ∀(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
        (σ:Fin 2→ℝ→ℕ→ℝ),
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,cGap≤σ b t j)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,σ b t j≤1)→
      (∀b,∀t∈Icc (0:ℝ) T,σ b t k=σObs)→
      (∀b,∀j≤N b,∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))→
      (∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) ε (μ₀ b))→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) 1 volume)→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) ⊤ volume)→
      (∀b,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ b j l y)→
      (∀b,∀j≤N b,∀l,(∫y:Plane,μ₀ b j l y)=1)→
      (∀b,∀j≤N b,∀l,HasCompactSupport (μ₀ b j l))→
      (∀b,∀j≤N b,∀l,AEStronglyMeasurable (Function.uncurry (μ b j l))
        (((volume:Measure ℝ).restrict (Icc 0 (H b))).prod (volume:Measure Plane)))→
      (∀b,∀t∈Icc (0:ℝ) T,centroid (μ b k i) t∈Metric.closedBall
        (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L k:Plane)) (δ*Scales.R L k))→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l:Fin 4,∀v∈Finset.univ.erase l,
        σ b t j*Scales.d q L j≤‖centroid (μ b j l) t-centroid (μ b j v) t‖)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ b j l t y=0)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (centroid (μ b j l) t) (σ b t j*Scales.d q L j/32)→μ b j l t y=0)→
      ∀(b₀:Fin 2→Plane),
      (∀b,μ₀ b k i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k) (b₀ b))→
      let d:=Scales.d q L k
      let τ:=Scales.tau q L k
      let ν:=fun b s=>CanonicalSpatialRescaling.density d 1 (μ b k i (time 0 τ s))
      let Vn:=fun b=>velocity 0 τ d (fun t=>HierarchyVelocitySplitting.nonself q L (N b) k i ε (fun j l=>μ b j l t))
      ∃G:Fin 2→ℝ→WeightedWienerSpace.Space ℤ,
        SourceDifferenceEstimate.Conclusion (η:=Scales.eta q L k) (H:=min (T/τ) τStar)
          (ε:=ε i) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) hκ ν Vn G ∧
        let Hcmp:=min (T/τ) τStar
        let Δ:=TranslatedGradientDifference.norm R (Vn 0) (Vn 1)
          (MaterialDiskForcingTime.firstMoment (ν 0)) (MaterialDiskForcingTime.firstMoment (ν 1))
        let D:=fun s=>wienerNorm (κ/2-Λ*s) 1
          (coefficients (weight (κ/4) 1) (G 0 (s/(Scales.eta q L k)^2)-G 1 (s/(Scales.eta q L k)^2)))
        ContinuousOn Δ (Icc 0 Hcmp) ∧ IntervalIntegrable Δ volume 0 Hcmp ∧
        (∀s∈Icc (0:ℝ) Hcmp,D s≤C*(∫u in 0..s,Δ u)) ∧
        ∀s:Icc (0:ℝ) Hcmp,∀ell:ℝ,0<ell→4*Scales.a q L k≤ell→
          ∀x₁ x₂:Plane,ell≤‖x₁-center (μ 0 k i (time 0 τ s))‖→
          ell≤‖x₂-center (μ 1 k i (time 0 τ s))‖→
          PhysicalComparison (d:=d) (η:=Scales.eta q L k) (κ:=κ) (Λ:=Λ)
            (fun b u=>μ b k i (time 0 τ u)) G s (Scales.Gamma q L k*ε i) ell x₁ x₂ :=by
  dsimp only
  obtain ⟨ηcmp,hηcmp,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hCompare⟩:=
    HierarchyWienerComparisonC1.exists_constants hc hc1 hObs hκ hκmax
  let η0:=min ηcmp (min (1/32) (1/(32*(J+1))))
  have hη0:0<η0:=lt_min hηcmp.1 (lt_min (by norm_num) (by positivity))
  refine ⟨η0,⟨hη0,(min_le_left _ _).trans_lt hηcmp.2⟩,
    τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ k N hT hTH hq hL hScale hδ hδmax hMargin hkN hη ε hε i
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hObserved htr hInit h1 hTop hpos hmass hCS hμ
    hlocal hsep hcarrier hLocal b0 hDisk
  have hηcmp' : Scales.eta q L k<ηcmp:=hη.trans_le (min_le_left _ _)
  obtain ⟨G,hCmp⟩:=hCompare hT hTH hq hL hScale hδ hδmax hMargin hkN hηcmp'
    ε hε i hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hObserved htr hInit
    h1 hTop hpos hmass hCS hμ hlocal hsep hcarrier hLocal b0 hDisk
  have hη32 : Scales.eta q L k≤1/32:=
    hη.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall : Scales.eta q L k≤1/(32*(J+1)):=
    hη.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hProd : (J+1)*Scales.eta q L k≤1/32:=by
    have hh:Scales.eta q L k≤(1/32)/(J+1):=by simpa only [div_div] using hSmall
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0<J+1)).mp hh
  have hJη : J*Scales.eta q L k≤1/32:=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Scales.eta_pos q L k).le).trans hProd
  have hCap : J*(Scales.eta q L k)^2≤1/1024:=by
    calc
      _=(J*Scales.eta q L k)*Scales.eta q L k:=by ring
      _≤(1/32:ℝ)*(1/32):=mul_le_mul hJη hη32 (Scales.eta_pos q L k).le (by norm_num)
      _=1/1024:=by norm_num
  have hTimeCmp : Λ*min (T/Scales.tau q L k) τStar≤κ/4:=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ.le).trans hTime
  refine ⟨G,hCmp,hCmp.2.1.1,hCmp.2.1.2.1,?_,?_⟩
  · intro s hs
    have hh:=hCmp.2.2.2.2.2.1 s hs
    rw [hCmp.2.2.1 s hs] at hh
    exact hh
  · intro s ell hell hFar x₁ x₂ hx₁ hx₂
    exact WienerEvolutionPhysicalFieldDifference.bounds (Scales.d_pos q L k)
      (Scales.eta_pos q L k) hκ hCap hΛ.le hTimeCmp hell
      (by simpa only [Scales.a] using hFar) hCmp.1 s (Scales.Gamma q L k*ε i) x₁ x₂ hx₁ hx₂

end EulerLean.Patch.HierarchyWienerPhysicalFieldComparisonC1
