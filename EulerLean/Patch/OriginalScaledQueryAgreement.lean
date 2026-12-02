import EulerLean.Patch.OriginalFamilyScaledOffset

/-! Compatibility of the full-age scaled-offset supplier with the real
phase lifts used by the coarser Euler graph comparison. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalScaledQueryAgreement
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open SourceNormalizationJetsC1 HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAngularPatchC1
open HierarchySourceCurrentWeightedDefectC1 QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

/-- Source constants may differ between the two material witnesses.
Their physical angular rates and physical-zero anchors agree on every
common closed prefix. -/
theorem equal_on {q L δ₀ δ₁ a b S U C₀ C₁ D₀ D₁ : ℝ} {k N : ℕ}
    {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {φ ψ : ℝ → ℝ}
    (hφ : PhaseWitnessData q L δ₀ a S C₀ D₀ k N Ω μ φ)
    (hψ : PhaseWitnessData q L δ₁ b U C₁ D₁ k N Ω μ ψ) {T : ℝ}
    (hTφ : T ≤ a+tau q L k*S) (hTψ : T ≤ b+tau q L k*U) : EqOn φ ψ (Icc 0 T) := by
  intro t ht
  have hx := ht.2.trans hTφ
  have hy := ht.2.trans hTψ
  have hD (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) : HasDerivAt (fun u=>φ u-ψ u) 0 s := by
    have h₀ := hφ.2.2.2.2.2.2.2.2.2.1 s ⟨hs.1,hs.2.trans_le hx⟩
    have h₁ := hψ.2.2.2.2.2.2.2.2.2.1 s ⟨hs.1,hs.2.trans_le hy⟩
    simpa only [sub_self] using! h₀.sub h₁
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun u=>φ u-ψ u) (f':=fun _ => (0:ℝ)) ht.1
    ((hφ.2.2.2.2.1.mono (Icc_subset_Icc le_rfl hx)).sub (hψ.2.2.2.2.1.mono (Icc_subset_Icc le_rfl hy)))
    hD intervalIntegrable_const
  simp only [intervalIntegral.integral_zero,hφ.2.2.2.2.2.2.1,hψ.2.2.2.2.2.2.1,sub_self,sub_zero] at hI
  exact sub_eq_zero.mp hI.symm

/-- Transport the scaled estimate using pointwise agreement only at
the physical times reached by the requested material clock. -/
theorem scaled_query {q L tin S T Cscaled Cevt : ℝ} {n : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {φ ψ : Fin 2 → ℝ → ℝ}
    (hEnd : tin+tau q L n*S ≤ T) (hEq : ∀ h, EqOn (φ h) (ψ h) (Icc 0 T))
    (hQuery : ScaledQueryData q L tin S Cscaled Cevt n μ φ) :
    ScaledQueryData q L tin S Cscaled Cevt n μ ψ := by
  intro s hs
  have hτ := tau_pos q L n
  have h₀ := mul_le_mul_of_nonneg_left hs.1 hτ.le
  have h₁ := mul_le_mul_of_nonneg_left hs.2 hτ.le
  have ht : time tin (tau q L n) s ∈ Icc (0:ℝ) T := by
    dsimp only [time]
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne'] at h₀
    exact ⟨by linarith only [h₀],(add_le_add_right h₁ tin).trans hEnd⟩
  have h := hQuery s hs
  dsimp only at h ⊢
  simpa only [hEq 0 ht,hEq 1 ht] using h

/-- The quiet budget, quiet full-age offset and all scaled queries can
be used with any original physical-zero material witnesses, including
the lifts already fixed by the lower graph construction. -/
theorem from_original : ∃ Cscaled > 0, ∀ {q L B δ rn CQ T : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L → 0 < δ → δ ≤ 1/64 → 0 < rn → rn ≤ 1/16 →
    (∀ m, 4*(d q L m*rn) < δ*R L m) → (∀ m, B*ReferenceBox.width q L m < 1/16) →
    1 ≤ CQ → Real.log (eventConstant (2*CQ))/(beta q+2) ≤ L → n < N → 0 < T → T ≤ 1 →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ ψ : ℝ,
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ n, CenteredChart.axesCLM (fun i=>center (density (d q L j) 1 (μ 1 j i t))) ∈ SourceQuietChartClosure.sourceBox) →
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) {Cf Df : ℝ},
    (∀ (j : Fin (n+1)) (h : Fin 2), PhaseWitnessData q L δ 0 (T/tau q L j) Cf Df j N (Ω h) (μ h) (Φ j h)) →
    QuietPatchBudgetData q L δ rn (2*CQ) N (Ω 0) (μ 0) ∧
    QuietOffsetGrowthData q L (eventConstant (2*CQ)) N (μ 0) ∧
    ∀ (j : Fin (n+1)) (tin S : ℝ), 0 ≤ tin → 0 ≤ S → tin+tau q L j*S ≤ T →
      ScaledQueryData q L tin S Cscaled (eventConstant (2*CQ)) j μ (Φ j) := by
  obtain ⟨_,_,_,_,Cscaled,hCs,hOffset⟩ := OriginalFamilyScaledOffsetHelper.exists_constants
  refine ⟨Cscaled,hCs,?_⟩
  intro q L B δ rn CQ T N n hq₀ hq hL hSc hδ hδm hrn hrnm hMargin hWidth hCQ hExtra hn hT hEnd
    p u eQ eT hQuiet hTag hLower ψ
  dsimp only
  intro hBox Φ Cf Df hPh
  obtain ⟨Ψ,hOld,hGrowth,hScaled⟩ := hOffset hq hL hSc hδ hδm hrn hrnm hMargin hWidth hCQ hExtra
    p u eQ eT hQuiet hTag hLower ψ n hn T hT hEnd hBox
  refine ⟨hOld.2.1,hGrowth,?_⟩
  intro j tin S htin hS hTime
  have hJ : T ≤ 0+tau q L j*(T/tau q L j) := by rw [zero_add,mul_div_cancel₀ _ (tau_pos q L j).ne']
  exact scaled_query hTime (fun h => equal_on (hOld.1.1 j h) (hPh j h) hJ hJ) (hScaled j tin S htin hS hTime)

end EulerLean.Patch.OriginalScaledQueryAgreement
