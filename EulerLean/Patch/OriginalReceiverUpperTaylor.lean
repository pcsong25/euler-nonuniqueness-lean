import EulerLean.Patch.OriginalFamilyParameterCompatibility
import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1

/-! The upper Taylor estimates on the two original finite Euler
histories, with the material mean and the real chart lift of each. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverUpperTaylor
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField FullChartSmooth
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedLowerCoordinateC1
open SelectedFineUpperOffsetAffineHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The upper Taylor packet for both original families follows from
exact transport, the quiet macro stop, the triggered carriers and the
current material chart rows. The index can be zero. -/
theorem at_time {q L B δ rn CQ T t : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hn : n ≤ N)
    (hSize : 2*d q L n ≤ δ*R L n) (hT : T ≤ 1) (ht : t ∈ Icc (0:ℝ) T)
    (p : Parameters q L B N) (v : VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ))
    (hQuiet : QuietData q L B δ rn CQ N eQ p) (hTtag : TriggeredHierarchyEulerParameterFamily.TagData p v eT)
    (ψ : ℝ) (φ : Fin 2 → ℝ → ℝ) :
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h) t
    (∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (Z 1+(R L j:Plane)) (δ*R L j) → μ 1 j i t x=0) →
    ActualReceiverCenteredPaths.ChartRows q L T n μ φ →
    FineUpperOffsetData q L δ n (fun _ => N) μ t Z φ := by
  dsimp only
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
  let μ₀ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let X := fun h : Fin 2 => if h=0 then (eQ p).flow else (eT ψ).flow
  let Y := fun h : Fin 2 => if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let Z := fun h => TransportedCanonicalReference.reference 1 (Ω h) t
  intro hMacro hChart
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT⟩
  obtain ⟨hFQ,hΩQ,h1Q,hTopQ,_,hTrQ,hPQ,_⟩ :=
    QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  obtain ⟨hFT,_,_,_,_,hTrT,hPT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTtag ψ
  have hMacroQ (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (Z 0+(R L j:Plane)) (δ*R L j) → μ 0 j i t x=0 := by
    let k : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have hR := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j) hFQ hΩQ h1Q hTopQ
      (μ 0 j) (μ₀ 0 j) (hTrQ j) (fun i => (hPQ j hj i).1) (fun i => (hPQ j hj i).2.1)
      (fun i => (hPQ j hj i).2.2.1) (fun i => (hPQ j hj i).2.2.2.1)
      (fun i => (hPQ j hj i).2.2.2.2.1) (fun i => (hPQ j hj i).2.2.2.2.2) (R L j:Plane)
    have hRaw := (hQuiet.2.2.2.2.2.2.2.2.2.2 t ht1 k).2.2.1
    exact (((hR.2.2.2.2.2.1 t ht1 (δ*R L j) (mul_nonneg hδ (R_pos L j).le))).mp hRaw.le) i
  apply fine_upper_offset_from_original hL hδ hδmax n (fun _ => N) (fun _ => hn) (fun _ => 1)
    Ω X Y _ μ μ₀ _ _ _ _ _ t (fun _ => ht1) Z _ hSize φ
    (fun h => (hChart t ht h).2.1) (fun h => (hChart t ht h).2.2.1) (fun h => (hChart t ht h).2.2.2)
  · intro h; fin_cases h <;> first | exact hFQ | exact hFT
  · intro h j _ i; fin_cases h <;> first | exact hTrQ j i | exact hTrT j i
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j hj i).1 | exact (hPT j hj i).1
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j hj i).2.1 | exact (hPT j hj i).2.1
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j hj i).2.2.1 | exact (hPT j hj i).2.2.1
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j hj i).2.2.2.1 | exact (hPT j hj i).2.2.2.1
  · intro h j hj i; fin_cases h <;> first | exact hMacroQ j hj i | exact hMacro j hj i

end EulerLean.Patch.OriginalReceiverUpperTaylor
