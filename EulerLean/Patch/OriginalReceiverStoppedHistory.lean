import EulerLean.Patch.PresectionEntryDiscrepancy

/-! Stopped support and the preliminary origin on the exact charts
and graph paths used by one pair of original Euler histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverStoppedHistory
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 ClusterCorrectedTransport HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyMatchedLowerGradientBoundC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Enlarge only the stated core radius in the quiet bound. The tagged
evolution and selected quiet datum in every other conclusion are the same. -/
theorem quiet_radius_mono {q L B δ r r' C : ℝ} {N : ℕ} {hq₀ : 1 < q}
    {e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p : Parameters q L B N} (hr : r ≤ r') (hQ : QuietData q L B δ r C N e p) :
    QuietData q L B δ r' C N e p := by
  obtain ⟨hSol,hTag,hPartition,hFactory,hMoment,hCenters,hU,hInitial,hPrefix,hBound,hStop⟩ := hQ
  refine ⟨hSol,hTag,hPartition,hFactory,hMoment,hCenters,hU,hInitial,hPrefix,hBound,?_⟩
  intro t ht j
  obtain ⟨hb,hCore,hMacro,hVar⟩ := hStop t ht j
  exact ⟨hb,hCore.trans_le (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr (by norm_num)) (d_pos q L j).le),hMacro,hVar⟩

/-- Convert the stopped maximum over the initial material labels into
the actual support statement at the same time, center and radius. -/
theorem triggered_carrier {q L B δ T : ℝ} {N : ℕ} {hq₀ : 1 < q} (hδ : 0 ≤ δ) (hT : T ≤ 1)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let Ω := (e ψ).vorticity
    let F := IntervalContinuousFlow.forward 1 (fun z => canonicalVelocity (Ω z))
    let Z := TransportedCanonicalReference.reference 1 Ω
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ z => Z z+(R L j:Plane)) t ≤ δ*R L j) →
    ∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(R L j:Plane)) (δ*R L j) → μ j i t x=0 := by
  dsimp only
  intro hMacro t ht j hj
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  obtain ⟨hF,hΩ,h1,hTop,_,hTr,hP,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hR := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j) hF hΩ h1 hTop
    (μ j) (μ₀ j) (hTr j) (fun i => (hP j hj i).1) (fun i => (hP j hj i).2.1)
    (fun i => (hP j hj i).2.2.1) (fun i => (hP j hj i).2.2.2.1)
    (fun i => (hP j hj i).2.2.2.2.1) (fun i => (hP j hj i).2.2.2.2.2) (R L j:Plane)
  exact (hR.2.2.2.2.2.1 t ⟨ht.1,ht.2.trans hT⟩ (δ*R L j) (mul_nonneg hδ (R_pos L j).le)).mp (hMacro t ht j hj)

/-- Physical initial equality and continuity for the already chosen
material charts and matching graph histories, including the empty
coarser maximum. -/
theorem anchored {q L B δ rn CQ T κ Λ J R M C τStar Cphase Cres : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hn : n < N) (hT : 0 ≤ T) (hT1 : T ≤ 1) (hStar : 0 ≤ τStar) (hκ : 0 < κ)
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQuiet : QuietData q L B δ rn CQ N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hLower : LowerMatchingData q L B N p u eQ eT) (ψ : ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) :
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cphase Cres j N (Ω h) (μ h) (Φ j h)) →
    ClosedParameterData q L T n μ Φ →
    (∀ (j : Fin n) (i : Fin 4), DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M)
      (C:=C) (τStar:=τStar) hκ (fun _=>N) strength μ j i (G j i)) → (∀ j : Fin n, T/tau q L j ≤ τStar) →
    PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G 0=0 ∧
    ContinuousOn (PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G) (Icc 0 T) ∧
    ∀ S, tau q L n*S ≤ T → ContinuousOn (fun s => PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G (tau q L n*s)) (Icc 0 S) := by
  dsimp only
  intro hPh hCl hDonor hClock
  refine ⟨PresectionEntryDiscrepancy.initial hn hT hStar hκ p u eQ eT hLower ψ Φ G hPh hDonor,?_⟩
  obtain ⟨hFQ,hΩQ,h1Q,hTopQ,_,hTrQ,hPQ,_⟩ := QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  obtain ⟨hFT,hΩT,h1T,hTopT,_,hTrT,hPT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω₀ := fun h : Fin 2 => if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X := fun h : Fin 2 => if h=0 then (eQ p).flow else (eT ψ).flow
  let Y := fun h : Fin 2 => if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  let μ₀ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  apply PresectionEntryDiscrepancy.continuous (Ω:=Ω) (Ω₀:=Ω₀) (X:=X) (Y:=Y) zero_lt_one hT1 hT hκ
    _ _ _ _ (fun _ => N) _ μ₀ _ _ _ _ Φ G hCl hDonor hClock
  · intro h; fin_cases h <;> first | exact hFQ | exact hFT
  · intro h; fin_cases h <;> first | exact hΩQ | exact hΩT
  · intro h; fin_cases h <;> first | exact h1Q | exact h1T
  · intro h; fin_cases h <;> first | exact hTopQ | exact hTopT
  · intro h j _ i; fin_cases h <;> first | exact hTrQ j i | exact hTrT j i
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j (hj.trans hn.le) i).1 | exact (hPT j (hj.trans hn.le) i).1
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j (hj.trans hn.le) i).2.2.2.2.1 | exact (hPT j (hj.trans hn.le) i).2.2.2.2.1
  · intro h j hj i; fin_cases h <;> first | exact (hPQ j (hj.trans hn.le) i).2.2.2.2.2 | exact (hPT j (hj.trans hn.le) i).2.2.2.2.2

end EulerLean.Patch.OriginalReceiverStoppedHistory
