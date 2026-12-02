import EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1
import EulerLean.Patch.TriggeredHierarchyInitialNonUPrefixC1
import EulerLean.Patch.TriggeredHierarchySourceBoxImpulseGrowthC1
import EulerLean.Patch.TriggeredHierarchySourceBoxGroupedCostC1

/-!
# A genuine positive physical-zero impulse prefix of the SAME triggered history

The actual common macro prefix and actual lower-index non-U prefix are
intersected at their literal original physical times. All geometric inputs
to the existing source-box impulse and grouped-cost theorems are derived
inside this proof. Only STRICTLY lower indices are assigned chart bounds;
the arbitrary rotated top state is retained without a small-chart claim.
No new family, phase, clock, future geometry or initial-impulse law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialImpulsePrefixC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_prefix {q L B δ r C : ℝ} {N : ℕ} {hq0 : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3 * Scales.alpha q * L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 1 ≤ C)
    (hb : ∀ k : ℕ, B * Scales.ReferenceBox.width q L k < 1/16)
    (hEta : ∀ n : Fin (N+1), (n : ℕ) < N → Scales.eta q L n < r)
    (p : Parameters q L B N) (v : VortexState)
    (hMargin : ∀ n : ℕ, Scales.a q L n + max 2 ‖ConfigurationField.centralState v.1 v.2‖ *
      Scales.d q L n ≤ δ * Scales.R L n / 2)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    ∃ S : ℝ, 0 < S ∧ S ≤ 1 ∧
      (∀ t ∈ Icc (0 : ℝ) S, ∀ n ≤ N, ∀ i : Fin 4,
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
          (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
          (3 * δ * Scales.R L n / 4) → TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t x = 0) ∧
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
          (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
          (δ * Scales.R L n) → TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t x = 0) ∧
        SourceEssentialSupport.essentialSupport (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t) ⊆
          Metric.ball (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
            (δ * Scales.R L n)) ∧
      (∀ t ∈ Icc (0 : ℝ) S, ∀ n < N,
        let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i
        let μ0 := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ n i
        let F := IntervalContinuousFlow.forward 1 (fun s => canonicalVelocity ((e ψ).vorticity s))
        let d := Scales.d q L n
        let b := fun i => center (μ i t)
        let c := SourceRigidResidual.mean b
        let y := fun i => center (CanonicalSpatialRescaling.density d 1 (μ i t))
        SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ) t < r*d ∧
        (∑ i : Fin 4, variance (μ i t)) < 8*C*(Scales.a q L n)^2 ∧
        CenteredChart.axesCLM y ∈ interior SourceQuietChartClosure.sourceBox ∧
        (∃ A U V θ : ℝ, ∃ ξ : Plane, |A-1| < 1/16 ∧ |U| < 1/16 ∧ |V| < 1/16 ∧ ‖ξ‖ < 1/16 ∧
          CenteredChart.axesCLM y = FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) ∧
        (∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (b i) (r*d) → μ i t x = 0) ∧
        (∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i) d → μ i t x = 0) ∧
        (∀ i, Integrable (fun x : Plane => μ i t x • x) volume ∧
          Integrable (fun z : Plane => CanonicalSpatialRescaling.density d 1 (μ i t) z • z) volume ∧
          center (CanonicalSpatialRescaling.density d 1 (μ i t)) = d⁻¹ • b i ∧
          Integrable (fun x : Plane => μ i t x * ‖x-b i‖^2) volume ∧
          0 ≤ variance (μ i t) ∧ variance (μ i t) ≤ d^2) ∧
        ‖GeneralPairs.d₁ b‖ * (‖GeneralPairs.m₁ b-c‖ + ‖GeneralPairs.d₁ b‖) +
          ‖GeneralPairs.d₂ b‖ * (‖GeneralPairs.m₂ b-c‖ + ‖GeneralPairs.d₂ b‖) +
          (∑ i : Fin 4, variance (μ i t)) ≤ 52*d^2) ∧
      ∀ nPrev : ℕ, nPrev+1 < N →
        let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
        let Γ := Scales.Gamma q L (nPrev+1)
        let d := Scales.d q L (nPrev+1)
        let ω := ClusterVarianceDynamics.clusterVorticity (fun i => Γ*ConfigurationField.strength i) (μ (nPrev+1))
        let I := TransportMoment.centroid ω
        let H := 256*Scales.h L^Scales.beta q*Scales.R L nPrev^(Scales.nu q-3)
        let M := 64*Scales.h L^Scales.beta q
        let ξ := fun t => (CenteredChart.axesCLM
          (fun i => center (CanonicalSpatialRescaling.density d 1 (μ (nPrev+1) i t)))).2
        Integrable (fun x : Plane => ω 0 x • x) volume ∧ I 0 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) S,
          (∀ i, Integrable (fun x : Plane => μ (nPrev+1) i t x • x) volume ∧
            Integrable (fun y : Plane => CanonicalSpatialRescaling.density d 1 (μ (nPrev+1) i t) y • y) volume ∧
            center (CanonicalSpatialRescaling.density d 1 (μ (nPrev+1) i t)) =
              d⁻¹ • center (μ (nPrev+1) i t)) ∧
          I t = (2*Γ*d) • ξ t ∧
          ‖I t‖ ≤ 52*H*Γ*d^2*t*Real.exp (M*t) ∧
          ‖ξ t‖ ≤ 26*H*d*t*Real.exp (M*t) := by
  classical
  obtain ⟨M,hM,hNorm,hTM,hTM1,_,hMacro⟩ := TriggeredHierarchyCommonMacroPrefixC1.common_prefix
    p v hq (Scales.L_pos_of_log_eight_le hL).le hδ hb hMargin he
  obtain ⟨tp,htp,htp1,hLower⟩ := TriggeredHierarchyInitialNonUPrefixC1.exists_prefix
    hr hC hb hEta p v he ψ
  let tMacro := QuietHierarchyInitialCarrier.prefixTime q L δ M N
  let S := min tMacro tp
  have hS : 0 < S := lt_min hTM htp
  have hS1 : S ≤ 1 := (min_le_left _ _).trans hTM1
  have hSM : S ≤ tMacro := min_le_left _ _
  have hSP : S ≤ tp := min_le_right _ _
  have hTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : t ∈ Icc (0 : ℝ) 1 :=
    ⟨ht.1,ht.2.trans hS1⟩
  have hMacroNat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) (n : ℕ) (hn : n ≤ N) (i : Fin 4) :=
    hMacro ψ t ⟨ht.1,ht.2.trans hSM⟩ ⟨n,Nat.lt_succ_of_le hn⟩ i
  have hClosed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) (n : ℕ) (hn : n ≤ N) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
        (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
        (δ*Scales.R L n) → TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t x = 0 := by
    have hh := (hMacroNat t ht n hn i).1
    change ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
      (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
      (3*δ*Scales.R L n/4) →
      TriggeredHierarchyEulerParameterFamily.tag p v e ψ (⟨n,Nat.lt_succ_of_le hn⟩,i) t x = 0 at hh
    filter_upwards [hh] with x hx hout
    have hSmall : 3*δ*Scales.R L n/4 ≤ δ*Scales.R L n := by
      nlinarith only [mul_pos hδ (Scales.R_pos L n)]
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn] using
      hx (fun hin => hout (Metric.closedBall_subset_closedBall hSmall hin))
  have hNonU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) (n : ℕ) (hn : n < N) :=
    hLower t ⟨ht.1,ht.2.trans hSP⟩ ⟨n,Nat.lt_succ_of_le hn.le⟩ hn
  have hCore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) (n : ℕ) (hn : n < N) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
        (center (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t)) (Scales.d q L n) →
        TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t x = 0 := by
    have hh := (hNonU t ht n hn).2.2.2.2 i
    have hrd : r * Scales.d q L n ≤ Scales.d q L n := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hr1 (Scales.d_pos q L n).le)
    filter_upwards [hh] with x hx hout
    exact hx (fun hin => hout (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball hrd hin)))
  have hChart (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) (n : ℕ) (hn : n < N) :
      ∃ a : FullChartSmooth.Parameters, a.1 ∈ smallSaddleBox ∧ ‖a.2.2‖ ≤ 1/16 ∧
        CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
          (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t))) = FullChartSmooth.inverseTuple a := by
    have hx : CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t))) ∈ SourceQuietChartClosure.sourceBox :=
      interior_subset (hNonU t ht n hn).2.2.1
    exact hx
  refine ⟨S,hS,hS1,?_,?_,?_⟩
  · intro t ht n hn i
    have hh := hMacroNat t ht n hn i
    refine ⟨?_,hClosed t ht n hn i,?_⟩
    · simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn] using hh.1
    · simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn] using hh.2
  · intro t ht n hn
    have hh := hNonU t ht n hn
    have hCost := TriggeredHierarchySourceBoxGroupedCostC1.at_time p v he ψ t (hTime t ht)
      n hn.le (hCore t ht n hn) (hChart t ht n hn)
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,hCore t ht n hn,
      hCost.1,hCost.2.2.2.2.2⟩
  · intro nPrev hn
    exact TriggeredHierarchySourceBoxImpulseGrowthC1.bound hq hL hScale hδ hδmax hS.le hS1
      p v he ψ hn.le (TransportedCanonicalReference.reference 1 (e ψ).vorticity)
      hClosed (fun t ht => hCore t ht (nPrev+1) hn) (fun t ht => hChart t ht (nPrev+1) hn)

end EulerLean.Patch.TriggeredHierarchyInitialImpulsePrefixC1
