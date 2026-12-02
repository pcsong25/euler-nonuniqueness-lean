import EulerLean.Patch.HierarchyNormalizedSourceNormCostC1

/-!
# Literal hardcoded exterior concentration cost on the original normalized clock

Source PDF pp.23--24,30--35,(3.11)--(3.12),(4.4). The SAME original
canonical/tag history and INITIAL finite signed partition identify the
normalized REMOTE field with the literal hardcoded source exterior at
EVERY closed time and EVERY spatial point. Genuine equality on an OPEN
interior time neighborhood precedes all joint material derivatives.
The frozen point direction and ENTIRE receiving union keep independent
indices. Endpoint material jets are neither used nor assigned.

The certified actual remote norm cost gives genuine L1 BEFORE its AE
transfer and the unchanged numerical bound. No field/jet identity,
normalized norm integrability or numerical allowance is an input.
Original contained tin+tau*s clocks and probability-density divisor ONE
are retained; stopped history construction, W and rotation are separate.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceLiteralNormCostC1
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem cost_eq_of_closed_slices {S r : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) {F G : ℝ → Plane → Plane}
    (hEq : ∀ s∈Icc (0:ℝ) S, F s=G s) {s : ℝ} (hs : s∈Ioo (0:ℝ) S) :
    SourceNormalizedNormCostC1.cost r ε b F s=SourceNormalizedNormCostC1.cost r ε b G s := by
  have hSlice:=hEq s (Ioo_subset_Icc_self hs)
  have hJ (x:Plane) : spatialJacobian (Function.uncurry F) (s,x)=
      spatialJacobian (Function.uncurry G) (s,x):=by
    change fderiv ℝ (F s) x=fderiv ℝ (G s) x
    rw [hSlice]
  have hH (x:Plane) : spatialHessian (Function.uncurry F) (s,x)=
      spatialHessian (Function.uncurry G) (s,x):=by
    change fderiv ℝ (fun y=>spatialJacobian (Function.uncurry F) (s,y)) x=
      fderiv ℝ (fun y=>spatialJacobian (Function.uncurry G) (s,y)) x
    rw [show (fun y=>spatialJacobian (Function.uncurry F) (s,y))=
      (fun y=>spatialJacobian (Function.uncurry G) (s,y)) from funext hJ]
  have hPoint (i:ι) : PrescribedExteriorTransport.sourcePointVelocity ε b F s i=
      PrescribedExteriorTransport.sourcePointVelocity ε b G s i:=by
    dsimp only [PrescribedExteriorTransport.sourcePointVelocity]
    rw [hSlice]
  have hMaterial (i:ι) (x:Plane) : materialJacobian (Function.uncurry F)
      (PrescribedExteriorTransport.sourcePointVelocity ε b F s i) (s,x)=
      materialJacobian (Function.uncurry G)
        (PrescribedExteriorTransport.sourcePointVelocity ε b G s i) (s,x):=by
    have hJG : spatialJacobian (Function.uncurry F) =ᶠ[𝓝 (s,x)]
        spatialJacobian (Function.uncurry G):=by
      have hN : {p:ℝ×Plane | p.1∈Ioo (0:ℝ) S}∈𝓝 (s,x):=
        (isOpen_Ioo.preimage continuous_fst).mem_nhds hs
      filter_upwards [hN] with p hp
      change fderiv ℝ (F p.1) p.2=fderiv ℝ (G p.1) p.2
      rw [hEq p.1 (Ioo_subset_Icc_self hp)]
    unfold materialJacobian
    rw [hJG.fderiv_eq,hPoint]
  dsimp only [SourceNormalizedNormCostC1.cost,SourceExteriorNormIdentification.spatialNorm,
    SourceExteriorNormIdentification.hessianNorm,SourceExteriorNormIdentification.materialNorm]
  simp_rw [hJ,hH,hMaterial]

/-- Actual literal source A+B+H+H-squared is L1 and has the certified uniform cost. -/
theorem cost_bound {T q L δ c r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hsupp : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, centers (μ n) i t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hPoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i →
      c*Scales.d q L n ≤ ‖centers (μ n) i t-centers (μ n) j t‖)
    (hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    ∀ tin S:ℝ, 0≤tin → 0≤S → tin+τ*S≤T →
      let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
      let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
      let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
      IntervalIntegrable (SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn) volume 0 S ∧
        (∫ s in 0..S,SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn s)≤
          (65856+131072/c)*Scales.h L^Scales.beta q := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
  have hData:=HierarchyNormalizedSourceNormCostC1.cost_bound hT hT1 hq hL hScale hδ hδmax
    hc hc1 hr hnN hMargin ε hε hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    hsupp hμ hcarrier hCenters hPoint hSame
  intro tin S htin hS hEnd
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time tin τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg (Scales.tau_pos q L n).le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 (Scales.tau_pos q L n).le,hEnd]⟩
  have hSlices (s:ℝ) (hs:s∈Icc (0:ℝ) S) : Vn s=velocity tin τ d V s:=by
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε hflow hΩtr
      μ μ₀ htr hInit h1 hTop tin s (hTime s hs) x).2.2.2.2
  have hEqOpen : SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn =ᵐ[
      (volume:Measure ℝ).restrict (Ioo 0 S)]
      SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) (velocity tin τ d V):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact cost_eq_of_closed_slices ε (centers ν) hSlices hs
  have hEqClosed : SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn =ᵐ[
      (volume:Measure ℝ).restrict (Icc 0 S)]
      SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) (velocity tin τ d V):=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hEqOpen
  have hCost:=hData tin S htin hS hEnd
  have hI : IntervalIntegrable (SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn) volume 0 S:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hCost.1).congr hEqClosed.symm)
  refine ⟨hI,?_⟩
  have hEqO:=hEqClosed.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  rw [intervalIntegral.integral_congr_ae_restrict (by simpa only [uIoc_of_le hS] using hEqO)]
  exact hCost.2

end EulerLean.Patch.HierarchySourceLiteralNormCostC1
