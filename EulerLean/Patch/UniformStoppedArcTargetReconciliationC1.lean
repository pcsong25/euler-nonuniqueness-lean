import EulerLean.Patch.HierarchySourceArcContinuationUniformC1

/-!
Auxiliary stopped-arc reconciliation on one already fixed reference arc.
The scalar thresholds precede every scale, index, inherited age and prefix.
The target support radius is NOT substituted into Concentration's Hessian
norm: its original derivative radius remains unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformStoppedArcTargetReconciliation
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 Vortex ConfigurationField
open scoped ENNReal Topology

theorem gronwall_le_half {κ H target e₀ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hH : 0 ≤ H) (he₀ : 0 ≤ e₀) (hρ : 0 ≤ ρ)
    (hs : s ∈ Icc (0 : ℝ) H)
    (hEntry : e₀ * Real.exp (κ * H) ≤ target / 4)
    (hError : H * ρ * Real.exp (κ * H) ≤ target / 4) :
    (e₀ + s * ρ) * Real.exp (κ * s) ≤ target / 2 := by
  calc
    _ ≤ (e₀ + H * ρ) * Real.exp (κ * H) :=
      mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 hρ))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hκ))
        (Real.exp_pos _).le (add_nonneg he₀ (mul_nonneg hH hρ))
    _ = e₀ * Real.exp (κ * H) + H * ρ * Real.exp (κ * H) := add_mul _ _ _
    _ ≤ target / 2 := by linarith

/-- ONE entry tolerance and ONE all-later scale work for the old tube and
any already fixed scalar carrier radius. No physical interval is extended. -/
theorem exists_scalar_threshold {q H c C Cvar Cscalar rTarget δaux δtarget : ℝ}
    (hq : 3 ≤ q) (hH : 0 ≤ H) (hc : 0 < c) (hC : 0 ≤ C)
    (hVar : 0 ≤ Cvar) (hScalar : 0 ≤ Cscalar) (hr : 0 < rTarget)
    (hAux : 0 < δaux) (hTarget : 0 < δtarget) (Lbase : ℝ) :
    ∃ entry > 0, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < 1 ∧
        ∀ age : ℝ, 0 ≤ age → age ≤ (Scales.eta q L n) ^ (-1 / 2 : ℝ) →
          Cscalar * SupportScale.polynomialRadius (Scales.eta q L n) age < rTarget / 2) ∧
      ∀ n : ℕ, ∀ e₀ : ℝ, 0 ≤ e₀ → e₀ ≤ entry →
        e₀ * Real.exp ((3 / c ^ 2) * H) ≤ δaux / 4 ∧
        ∀ s ∈ Icc (0 : ℝ) H,
          (e₀ + s * Scales.SourceArcErrorSmall.errorBound q L c C Cvar n) *
            Real.exp ((3 / c ^ 2) * s) ≤ δtarget / 2 := by
  let κ := 3 / c ^ 2
  let ex := Real.exp (κ * H)
  let δ := min δaux δtarget
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hex : 0 < ex := Real.exp_pos _
  have hδ : 0 < δ := lt_min hAux hTarget
  let entry := δ / (4 * ex)
  have hentry : 0 < entry := div_pos hδ (by positivity)
  let tol := δtarget / (4 * ((1 + H) * ex))
  have htol : 0 < tol := by dsimp [tol]; positivity
  obtain ⟨η₀, hη₀, _, hSupport⟩ := SupportScale.exists_threshold hScalar (half_pos hr)
  obtain ⟨Lη, hLη, hLη0, hEta⟩ := Scales.SourceEtaSmall.exists_threshold hq hη₀ Lbase
  obtain ⟨Lρ, hLρ, hLρ0, hRho⟩ := Scales.SourceArcErrorSmall.exists_threshold
    hq hc hC hVar htol Lη
  refine ⟨entry, hentry, Lρ, hLη.trans hLρ, hLρ0, ?_⟩
  intro L hLate
  have hEtaAll := hEta L (hLρ.trans hLate)
  refine ⟨fun n => ⟨(hEtaAll n).1, (hEtaAll n).2.2,
    fun age hAge hAgeCap => hSupport _ (hEtaAll n).1 (hEtaAll n).2.1 age hAge hAgeCap⟩, ?_⟩
  intro n e₀ he₀ hEntry
  have hEntryBoth : e₀ * ex ≤ δ / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * ex)).mp hEntry
    nlinarith only [hh]
  refine ⟨hEntryBoth.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)), ?_⟩
  intro s hs
  let ρ := Scales.SourceArcErrorSmall.errorBound q L c C Cvar n
  have hρ : 0 ≤ ρ := by
    have hh := Scales.h_pos L
    have hτ := Scales.tau_pos q L n
    dsimp [ρ, Scales.SourceArcErrorSmall.errorBound]
    positivity
  have hρsmall : ρ < tol := hRho L hLate n
  have hForce : H * ρ * ex ≤ δtarget / 4 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * ((1 + H) * ex))).mp hρsmall
    nlinarith only [hh, mul_nonneg hρ hex.le]
  exact gronwall_le_half hκ hH he₀ hρ hs
    (hEntryBoth.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))) hForce

/-- The auxiliary arc is chosen once on the SAME given reference and Tplus.
Only the current prefix needs to lie in the physical Euler interval. The
old advertised radius controls scalar support; the actual Concentration
and its derivative Hessian norm retain the auxiliary radius cstar/16. -/
theorem exists_prefix_threshold
    {q Tplus a Cinit cGap δ δtarget rTarget Cfloor : ℝ} (hq : 3 ≤ q)
    (hTplus : 0 ≤ Tplus) (ha : a < 0) (hCinit : 1 ≤ Cinit)
    (hcGap : 0 < cGap) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hTarget : 0 < δtarget) (hrTarget : 0 < rTarget) (hFloor : 0 ≤ Cfloor)
    (u : ℝ → VortexState) (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ Vortex.collisionFree) :
    ∃ δarc > 0, ∃ cstar > 0, cstar ≤ 1/8 ∧ ∃ Cstar ≥ 4,
      (∀ y : Configuration, Metric.infDist y
        (SourceArcSetGeometry.arcSet Tplus (fun z => centralState (u z).1 (u z).2)) ≤ 2*δarc →
        (∀ i j : Fin 4, i ≠ j → 2*cstar ≤ ‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖ ≤ 2*Cstar) ∧
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ CArc ≥ 1, ∃ entry > 0,
    ∃ Larc : ℝ, 0 ≤ Larc ∧ ∀ L ≥ Larc,
      Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ Scales.ScaleMarginsAt q L ∧
      (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < η₀ ∧ Scales.eta q L n < 1) ∧
      (∀ n : ℕ, 4*(Scales.d q L n*(cstar/16)) < δ*Scales.R L n) ∧
    ∀ {T tin S : ℝ} (_hT : 0 < T) (_hT1 : T ≤ 1) (_htin : 0 ≤ tin)
      (_hS : 0 ≤ S) (_hST : S ≤ Tplus) {n N : ℕ} (_hnN : n ≤ N)
      (_hEnd : tin+Scales.tau q L n*S ≤ T)
      {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
      (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
      (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume)
      (_hΩTop : MemLp Ω₀ ⊤ volume)
      (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
      (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
      (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
      (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
      (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
      (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
      (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x) = 1)
      (_hCS : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
      (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
      (Z : ℝ → Plane) (_hZ : ContinuousOn Z (Icc tin (tin+Scales.tau q L n*S)))
      (_hcarrier : ∀ t ∈ Icc tin (tin+Scales.tau q L n*S), ∀ k ≤ N, ∀ j,
        ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x = 0)
      (_hCenters : ∀ t ∈ Icc tin (tin+Scales.tau q L n*S), ∀ j, centers (μ n) j t ∈
        Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
      (b0 : Fin 4 → Plane)
      (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] fun x => DiskDensity.density (Scales.a q L n) (x-b0 i))
      (_hInitial : ∀ i, variance (μ n i tin)+(Scales.d q L n)^2*deficit (Scales.a q L n) (μ n i tin)
        ≤ Cinit*(Scales.a q L n)^2)
      (_hInitial24 : ∀ i, (∫ x : Plane, μ n i tin x*‖x-center (μ n i tin)‖^24) ≤
        Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
      (_hInitialSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (center (μ n i tin))
          (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n))) →
            μ n i tin x = 0)
      (_hSame : ∀ t ∈ Ioo tin (tin+Scales.tau q L n*S),
        ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
        ∀ᵐ x ∂(volume : Measure Plane), μ k l t x ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ y ∂(volume : Measure Plane),
          μ k j t y ≠ 0 → cGap*Scales.d q L k ≤ ‖x-y‖),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let η := Scales.eta q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let Yc := fun s i => centers ν i s-SourceRigidResidual.mean (fun j => centers ν j s)
    let Cscalar := max Cfloor CArc
    ∀ θ ∈ Icc (0 : ℝ) (2*Real.pi),
      ‖Yc 0-SourceArcCenteredReference.reference (Circle.exp θ) u 0‖ ≤ entry →
      Integrable (LiteralNormSourceSupport.budget (cstar/16) strength ν Vn 0)
        ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      BddAbove (SourceRotationBudget.instantaneous (cstar/16) ν Vn 0 '' Icc (0 : ℝ) S) ∧
      SourceRotationBudget.total S (cstar/16) strength ν Vn 0 <
        HierarchySourceArcDefectC1.allowance cstar Cstar Tplus ∧
      HierarchySourceArcConcentrationC1.Concentration η (cstar/16) CArc (tin/τ) S ν un ∧
      (∀ s ∈ Icc (0 : ℝ) S,
        ‖Yc s-SourceArcCenteredReference.reference (Circle.exp θ) u s‖ ≤ δtarget/2 ∧
        Metric.infDist (Yc s)
          (SourceArcSetGeometry.arcSet Tplus (fun z => centralState (u z).1 (u z).2)) ≤ δtarget/2) ∧
      (∀ s ∈ Icc (0 : ℝ) S,
        Cscalar*SupportScale.polynomialRadius η (tin/τ+s) < rTarget/2) ∧
      ∀ s ∈ Icc (0 : ℝ) S, ∀ i,
        variance (ν i s)+deficit η (ν i s) ≤ Cscalar*η^2 ∧
        (∫ x : Plane, ν i s x*‖x-centers ν i s‖^24) ≤ Cscalar*(η*(1+tin/τ+s))^8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers ν i s)
            (Cscalar*SupportScale.polynomialRadius η (tin/τ+s)) → ν i s x = 0) := by
  obtain ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,Lc,hLc,hChoose⟩ :=
    HierarchySourceArcContinuationUniformC1.exists_threshold
      hq hTplus ha hCinit hcGap hδ hδmax u hu hfree
  have hScalar : 0 ≤ max Cfloor Ca := hFloor.trans (le_max_left _ _)
  obtain ⟨entry,hEntry,L₀,hL₀,hL₀0,hReconcile⟩ := exists_scalar_threshold
    hq hTplus hc (by linarith only [hCs]) (by linarith only [hCa,hCinit] : 0 ≤ 8*(Ca+Cinit))
    hScalar hrTarget hδa hTarget Lc
  refine ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,entry,hEntry,L₀,hL₀0,?_⟩
  intro L hLate
  obtain ⟨hL,hScale,hMargins,hEta,hMargin,_,hGiven⟩ := hChoose L (hL₀.trans hLate)
  obtain ⟨hScalarAll,hCompareAll⟩ := hReconcile L hLate
  refine ⟨hL,hScale,hMargins,hEta,hMargin,?_⟩
  intro T tin S hT hT1 htin hS hST n N hnN hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let η := Scales.eta q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Yc := fun s i => centers ν i s-SourceRigidResidual.mean (fun j => centers ν j s)
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hη : 0 < η := (hEta n).1
  intro θ hθ hEntryAt
  have hReconcileAt := hCompareAll n _ (norm_nonneg _) hEntryAt
  obtain ⟨hBI,hBB,hBudget,hCon,_,_,_,hCompare⟩ :=
    hGiven hT hT1 htin hS hST hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop
      hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
      θ hθ hReconcileAt.1
  refine ⟨hBI,hBB,hBudget,hCon,?_,?_,?_⟩
  · intro s hs
    have hh := hCompare θ hθ s hs
    have hBound := hReconcileAt.2 s ⟨hs.1,hs.2.trans hST⟩
    constructor
    · exact hh.1.trans (by simpa only [Scales.SourceArcErrorSmall.errorBound] using hBound)
    · exact hh.2.trans (by simpa only [Scales.SourceArcErrorSmall.errorBound] using hBound)
  · intro s hs
    have hAge : 0 ≤ tin/τ+s := add_nonneg (div_nonneg htin hτ.le) hs.1
    have hCap : tin/τ+S ≤ η^(-1/2 : ℝ) := by
      calc
        _ = (tin+τ*S)/τ := by field_simp
        _ ≤ 1/τ := div_le_div_of_nonneg_right (hEnd.trans hT1) hτ.le
        _ ≤ _ := Scales.inv_tau_le_eta_neg_half hq (Scales.L_pos_of_log_eight_le hL).le n
    exact (hScalarAll n).2.2 _ hAge ((add_le_add le_rfl hs.2).trans hCap)
  · intro s hs i
    have hRow := hCon.1 s hs i
    have hPoly : 0 ≤ SupportScale.polynomialRadius η (tin/τ+s) := by
      have hAge : 0 ≤ tin/τ+s := add_nonneg (div_nonneg htin hτ.le) hs.1
      exact mul_nonneg (Real.rpow_nonneg hη.le _)
        (Real.rpow_nonneg (by linarith only [hAge] : 0 ≤ 1+(tin/τ+s)) _)
    refine ⟨hRow.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
      hRow.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩
    filter_upwards [hRow.2.2.2.2.2.2.1] with x hx
    intro hout
    apply hx
    intro hin
    apply hout
    exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hin).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hPoly))

end EulerLean.Patch.UniformStoppedArcTargetReconciliation
