import EulerLean.Patch.OutgoingPairLiteralMaximumGrowthC1
import EulerLean.Patch.TopPhysicalUpperStart

/-! Reconstitute the measured outgoing section with the literal initial
maximum of the two vector and the two translated midpoint discrepancies.
Its growth coefficient is chosen before the orbit's physical section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OutgoingMeasuredDiscrepancy
open Set MeasureTheory Euler Vortex ConfigurationField Scales
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- The four entry errors in donor length units, with both midpoints
translated by the actual exterior trajectory at the section. -/
def entry (T q L tin : ℝ) (n : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (rot : Circle) : ℝ :=
  let τ := tau q L n
  let d := Scales.d q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun i => TransportMoment.centroid (ν i) 0
  let w := d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Gamma q L n) (μ n) tin (time tin τ 0)
  let z := SourceArcCenteredReference.reference rot u 0
  max (max ‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖ ‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)
    (max ‖GeneralPairs.m₁ y-w-GeneralPairs.m₁ z‖ ‖GeneralPairs.m₂ y-w-GeneralPairs.m₂ z‖)

private theorem sum_le_twice {x y : Plane} {b : ℝ} (h : max ‖x‖ ‖y‖ ≤ b) : ‖x‖+‖y‖ ≤ 2*b := by
  have hx := (le_max_left _ _).trans h
  have hy := (le_max_right _ _).trans h
  linarith

private theorem max_le_sum (x y : Plane) : max ‖x‖ ‖y‖ ≤ ‖x‖+‖y‖ :=
  max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- At the originally prepared finest donor all four entry errors vanish
for every choice of the original angle and every genuine prefix horizon. -/
theorem top_entry_eq_zero {q L B T : ℝ} {N : ℕ} {hq₀ : 1 < q} (hT : 0 < T) (hT1 : T ≤ 1)
    (p : Parameters q L B N) (u : ℝ → VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    entry T q L 0 N (e ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) u (Circle.exp ψ)=0 := by
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  obtain ⟨hF,hΩ,h1,htop,_,hTr,hRows,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hRef := CanonicalClusterExteriorReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hF hΩ h1 htop
    (Gamma q L N) (μ N) (μ₀ N) (hTr N) (fun i => (hRows N le_rfl i).1) (fun i => (hRows N le_rfl i).2.1)
    (fun i => (hRows N le_rfl i).2.2.2.2.1) (fun i => (hRows N le_rfl i).2.2.2.2.2) hz 0 hz
  obtain ⟨_,_,_,hVec,hMid,_⟩ := TriggeredHierarchyTopOutgoingMatchingC1.at_zero p u he ψ
  dsimp only [entry]
  dsimp only [μ] at hRef
  simp only [time,mul_zero,add_zero]
  rw [hRef]
  apply le_antisymm
  · exact max_le ((max_le_sum _ _).trans hVec.le) ((max_le_sum _ _).trans hMid.le)
  · exact (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- The same physical stage and potentials admit growth with precisely
ζ+η² as the entry quantity. The older allowance only bounds the measured
ζ when selecting numerical margins before the cutoff. -/
theorem exists_growth {K ap Cp : ℝ} (hK : 16 ≤ K) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hCp : 0 ≤ Cp) :
    ∃ C ≥ 1, ∀ {q L B T δ tin S rn Rp E Cg a C₀ : ℝ} {n N : ℕ} {hq₀ : 1 < q},
    n ≤ N → 0 < T → T ≤ 1 → 3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L →
    0 < δ → δ ≤ 1/64 → 136*h L^beta q < δ → 0 ≤ tin → 0 ≤ S → tin+tau q L n*S ≤ T →
    0 < rn → 0 < Rp → Rp < 3*rn/4 → Rp ≤ ap/64 → 3*(d q L n*rn) ≤ δ*R L n →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState), a < 0 →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u →
    ∀ {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ (ψ : ℝ) (rot : Circle),
      let Ω := (e ψ).vorticity
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let ζ := entry T q L tin n Ω μ u rot
      (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y=0) →
      OutgoingStageData q L T tin S rn ap Rp Cp Cg K E N n Ω μ u rot →
      0 ≤ ζ ∧ ζ ≤ Cg*E ∧ OutgoingStageData q L T tin S rn ap Rp Cp C K (ζ+(eta q L n)^2) N n Ω μ u rot := by
  obtain ⟨c,hc,hLiteral⟩ := OutgoingPairLiteralMaximumGrowth.exists_constant K ap Cp hK hap hapmax hCp
  refine ⟨2*c,by linarith only [hc],?_⟩
  intro q L B T δ tin S rn Rp E Cg a C₀ n N hq₀ hn hT hT1 hq hL hScale hδ hδmax hSmall htin hS hEnd
    hrn hRp hRrn hRap hMargin p u ha hSource e he ψ rot
  dsimp only
  intro hMacro hStage
  let τ := tau q L n
  let dₙ := d q L n
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let ν := SourceNormalizationExteriorC1.components tin τ dₙ (μ n)
  let y := fun s i => TransportMoment.centroid (ν i) s
  let z := SourceArcCenteredReference.reference rot u
  let w := fun s => dₙ⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Gamma q L n) (μ n) tin (time tin τ s)
  let f := fun s => GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let g := fun s => GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let fmid := fun s => GeneralPairs.m₁ (y s)-w s-GeneralPairs.m₁ (z s)
  let gmid := fun s => GeneralPairs.m₂ (y s)-w s-GeneralPairs.m₂ (z s)
  let ζ := entry T q L tin n Ω μ u rot
  let E' := ζ+(eta q L n)^2
  let M := HierarchyRemoteClockCapsC1.clockCap q L n
  obtain ⟨hF,hΩ,h1,hTop,hInit,hTr,hRows,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  obtain ⟨hu,hA,hV,hU,hC,hR,hDir,_⟩ := hSource
  have hPart : TriggeredHierarchyInitialData.initial q L B p (u 0) ψ =ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength μ₀ := Filter.Eventually.of_forall (congrFun hInit)
  have h := hLiteral hT hT1 hq hL hScale hδ hδmax hSmall hn hS htin hEnd (hF.restrict hT.le hT1)
    (hΩ.restrict hT1) h1 hTop μ μ₀ (fun j _ i => (hTr j i).restrict hT1) hPart
    (fun j hj i => (hRows j hj i).1) (fun j hj i => (hRows j hj i).2.1) (fun j hj i => (hRows j hj i).2.2.1)
    (fun j hj i => (hRows j hj i).2.2.2.1) (fun i => (hRows n hn i).2.2.2.2.1)
    (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hRows n hn i).2.2.2.2.2 hT1)
    hMacro ha u hu hA hV hU hC hR hDir rot hrn hRp hRrn hRap hMargin hStage
  have hNew : ∀ s ∈ Icc (0:ℝ) S,
      max ‖f s‖ ‖g s‖ ≤ c*(E'+M*s) ∧ max ‖fmid s‖ ‖gmid s‖ ≤ c*(E'*(1+s)+M*(s+s^2)) := h.2.2.2.2.2.2
  obtain ⟨P,Bp,Q,Bq,hP,hQ,hBounds,hM,hMS,hMom,hVec,hACv,hACm,hNon,hOld,hGeom,hRate⟩ := hStage
  have h0 := hOld 0 ⟨le_rfl,hS⟩
  change ‖f 0‖+‖g 0‖ ≤ Cg*(E+M*0) ∧ ‖fmid 0‖+‖gmid 0‖ ≤ Cg*(E*(1+0)+M*(0+0^2)) at h0
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),mul_one] at h0
  have hζ : 0 ≤ ζ := (norm_nonneg (f 0)).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨hζ,max_le ((max_le_sum _ _).trans h0.1) ((max_le_sum _ _).trans h0.2),
    P,Bp,Q,Bq,hP,hQ,hBounds,hM,hMS,hMom,hVec,hACv,hACm,hNon,?_,?_,hRate⟩
  · intro s hs
    obtain ⟨hv,hm⟩ := hNew s hs
    exact ⟨(sum_le_twice hv).trans_eq (by ring),(sum_le_twice hm).trans_eq (by ring)⟩
  · intro s hs
    refine ⟨?_,(hGeom s hs).2⟩
    have hqDiff : GeneralPairs.q (y s)-GeneralPairs.q (z s)=fmid s-gmid s := by
      dsimp only [GeneralPairs.q,fmid,gmid]
      abel
    have hM0 : 0 ≤ M := hM.le
    have hE0 : 0 ≤ E' := add_nonneg hζ (sq_nonneg _)
    have hKS : 1+s ≤ K+s := add_le_add ((by norm_num : (1:ℝ) ≤ 16).trans hK) le_rfl
    have hMpay : M*(s+s^2) ≤ (M*S)*(K+s) := by
      rw [show M*(s+s^2)=(M*s)*(1+s) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hM0) hKS (by linarith only [hs.1]) (mul_nonneg hM0 hS)
    have hMid : E'*(1+s)+M*(s+s^2) ≤ (E'+M*S)*(K+s) := by
      rw [add_mul E' (M*S) (K+s)]
      exact add_le_add (mul_le_mul_of_nonneg_left hKS hE0) hMpay
    calc
      _ = ‖fmid s-gmid s‖ := congrArg norm hqDiff
      _ ≤ ‖fmid s‖+‖gmid s‖ := norm_sub_le _ _
      _ ≤ 2*(c*(E'*(1+s)+M*(s+s^2))) := sum_le_twice (hNew s hs).2
      _ ≤ 2*(c*((E'+M*S)*(K+s))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMid (zero_le_one.trans hc)) (by norm_num)
      _ = _ := by ring

end EulerLean.Patch.OutgoingMeasuredDiscrepancy
