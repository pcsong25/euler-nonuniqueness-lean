import EulerLean.Patch.OriginalRetainedSectionGeometry
import EulerLean.Patch.OriginalHierarchyReferenceSpeed

/-! Both translating centers of the finite amplification are original
pointwise canonical trajectories. Their speed and all enclosing disks
hold together throughout the retained physical interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationReference
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open OriginalAmplificationState OriginalRetainedSectionGeometry
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped ENNReal Topology

def Bounds (q L δ H:ℝ) (N:ℕ) (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) : Prop :=
  let Z:=TransportedCanonicalReference.reference 1 Ω
  Z 0=0 ∧ ∀ t∈Icc (0:ℝ) H,HasDerivAt Z (canonicalVelocity (Ω t) (Z t)) t ∧
    ‖deriv Z t‖≤32*h L^beta q ∧ ∀ j≤N,∀ i:Fin 4,
      SourceEssentialSupport.essentialSupport (μ j i t)⊆Metric.closedBall (Z t+(R L j:Plane)) (δ*R L j)

private theorem from_radius {q L δ H:ℝ} {N:ℕ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*alpha q*L) (hδ:0≤δ) (hδ₁:δ≤1/64) (hUnit:H≤1)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hF:Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩ:Flow.ExactTransportOn 1 Ω Ω₀ X) (h1:MemLp Ω₀ 1 volume) (hTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (hPart:Ω₀=HierarchyVelocitySplitting.density q L N strength μ₀)
    (hTr:∀j i,Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) X)
    (hP:∀j≤N,∀i:Fin 4,MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ₀ j i x) ∧ (∫x:Plane,μ₀ j i x)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)))
    (hMacro:∀t∈Icc (0:ℝ) H,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun z=>canonicalVelocity (Ω z)))
      (fun _ z=>TransportedCanonicalReference.reference 1 Ω z+(R L j:Plane)) t≤δ*R L j) :
    Bounds q L δ H N Ω μ := by
  refine ⟨(TransportedCanonicalReference.bounds (q:=(3:ℝ)) zero_lt_one (by norm_num) hF hΩ h1 hTop le_rfl).2.1,?_⟩
  intro t ht
  have ht₁:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hUnit⟩
  have hCarrier (j:ℕ) (hj:j≤N) := by
    have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j) hF hΩ h1 hTop (μ j) (μ₀ j)
      (hTr j) (fun i=>(hP j hj i).1) (fun i=>(hP j hj i).2.1) (fun i=>(hP j hj i).2.2.1)
      (fun i=>(hP j hj i).2.2.2.1) (fun i=>(hP j hj i).2.2.2.2.1) (fun i=>(hP j hj i).2.2.2.2.2)
      (R L j:Plane)
    exact (hReg.2.2.2.2.2.1 t ht₁ (δ*R L j) (mul_nonneg hδ (R_pos L j).le)).mp (hMacro t ht j hj)
  have hSpeed:=OriginalHierarchyReferenceSpeed.at_time hq hL hScale hδ hδ₁ zero_lt_one hF hΩ h1 hTop
    strength (fun i=>by fin_cases i <;> norm_num [strength]) μ μ₀ (fun j _=>hTr j) hPart.eventuallyEq
    (fun j hj i=>(hP j hj i).1) (fun j hj i=>(hP j hj i).2.1) (fun j hj i=>(hP j hj i).2.2.1)
    (fun j hj i=>(hP j hj i).2.2.2.1) t ht₁ hCarrier
  refine ⟨hSpeed.1,hSpeed.2.2,?_⟩
  intro j hj i
  have hμ := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTr j i) (hP j hj i).2.1 t ht₁).1
  exact SourceEssentialSupport.support_subset_closed hμ.aestronglyMeasurable Metric.isClosed_closedBall (hCarrier j hj i)

theorem both {s:Settings} {N:ℕ} {hq₀:1<s.q} (f:FiniteFamily s N hq₀) {ψ H:ℝ}
    (hq:3≤s.q) (hL:Real.log 8≤s.L) (hScale:Real.log 2≤3*alpha s.q*s.L)
    (hδ:0≤s.δ) (hδ₁:s.δ≤1/64) (hUnit:H≤1)
    (hQ:QuietData s.q s.L s.B s.δ s.rn s.C N f.quiet f.p)
    (hT:TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered)
    (hTest:Tested f ψ H) :
    Bounds s.q s.L s.δ 1 N (f.vorticities ψ 0) (f.tags ψ 0) ∧
    Bounds s.q s.L s.δ H N (f.vorticities ψ 1) (f.tags ψ 1) := by
  obtain ⟨hFQ,hΩQ,h1Q,hTopQ,hPartQ,hTrQ,hPQ,_⟩ :=
    QuietHierarchyFiniteTagDataC1.properties hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 f.p
  obtain ⟨hFT,hΩT,h1T,hTopT,hPartT,hTrT,hPT,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties f.p (s.u 0) hT ψ
  refine ⟨from_radius hq hL hScale hδ hδ₁ le_rfl hFQ hΩQ h1Q hTopQ _ _ hPartQ hTrQ hPQ ?_,
    from_radius hq hL hScale hδ hδ₁ hUnit hFT hΩT h1T hTopT _ _ hPartT hTrT hPT hTest.1⟩
  intro t ht j hj
  exact (hQ.2.2.2.2.2.2.2.2.2.2 t ht ⟨j,Nat.lt_succ_of_le hj⟩).2.2.1.le

end EulerLean.Patch.OriginalAmplificationReference
