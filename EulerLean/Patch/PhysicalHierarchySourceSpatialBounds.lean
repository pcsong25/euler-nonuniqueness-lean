import EulerLean.Patch.PhysicalHierarchySourceSpatialNormC0
import EulerLean.Scales.ExteriorHierarchyCoarseSums
import EulerLean.Scales.ExteriorClockCosts
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Quantitative literal physical remote spatial norms and their true costs

Source PDF pp.24,30--32. The original other-index/all-four signed field
excludes the ENTIRE observed configuration. Existing genuine off-source
Hessian rows and finite derivative identities are combined with the
proved COARSE cubic hierarchy sum to include EVERY observed index,
including n=0. The resulting actual Hessian bound is exactly
256*h^beta*R_n^(nu-3); the stronger adjacent-radius n>=1 estimate is not
silently used at the outermost index. No scale exponent is invented.

SAME original MP transport and INITIAL probability/L1/Top data derive
all current source properties. ALL four receiving closed2r balls lie in
the genuine open doubled configuration tube by the actual localization
and strict margin. Only then are the literal union norms bounded by
64*h^beta and the coarse Hessian envelope. Actual RAW finiteness and
compact norm identities precede toReal, and genuine time L1 precedes
all physical integral comparisons.

The original physical clock/scales and signed Gamma factors are retained.
The spatial-only 4.4 cost is bounded by 65856*h^beta when T<=1, using the
already-proved exact clock identities. The zero B passed to that scalar
lemma merely encodes the THREE spatial contributions: no actual material
field is claimed to vanish. No B budget, time infinity, endpoint material
jet, height VALUE, normalized frame, future confinement or constructed
stopped finite history is assumed or asserted.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
open Set Filter MeasureTheory Euler MaterialStreamHessian KernelSecondOperator KernelGradient
open scoped ENNReal Topology

theorem hessian_bound_all_indices {q L δ : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) {n N : ℕ} (hnN : n ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (μ : ℕ → Fin 4 → Plane → ℝ) (Z x : Plane)
    (hμ : ∀ k ≤ N, ∀ j, Integrable (μ k j) volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ k j y)=1)
    (hcarrier : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j y=0)
    (hx : x ∈ Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)) :
    ‖fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ)) x‖ ≤
      256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)) := by
  let s := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ s) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hsource (k : ℕ) (hk : k ∈ s) (j : Fin 4) :=
    HierarchyExteriorHessian.source_hessian_bound hL hδ hδmax (Finset.mem_erase.mp hk).1.symm Z x
      (hμ k (hkN k hk) j) (hpos k (hkN k hk) j) (hmass k (hkN k hk) j)
      (Metric.ball_subset_closedBall hx) (hcarrier k (hkN k hk) j)
  obtain ⟨hRows,hDF⟩ := HierarchyExteriorHessian.finite_field_second_derivative
    hL hδ hδmax ε μ Z x hμ hpos hmass hcarrier hx
  rw [hDF.fderiv]
  let D (k : ℕ) (j : Fin 4) := antiLinearMap.comp
    (∫ y : Plane, μ k j y • antiLinear (2*Complex.I/(star (x-y))^3))
  have hD (k : ℕ) (hk : k ∈ s) (j : Fin 4) :
      ‖D k j‖ ≤ 16/(max (Scales.R L n) (Scales.R L k))^3 := by
    dsimp only [D]
    rw [←(hsource k hk j).2.1.fderiv]
    exact (hsource k hk j).2.2
  have hh := HierarchyExteriorHessian.norm_signed_four_operator_sum_le s (Scales.Gamma q L) ε D
    (fun k => 16/(max (Scales.R L n) (Scales.R L k))^3)
    (fun k _ => (Scales.Gamma_pos q L k).le) hε hD
  apply hh.trans
  calc
    _ = 64*∑ k ∈ s, Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^3 := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ 64*(4*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [HierarchyExteriorHessian.other_index_mass_sum_eq (Scales.L_pos_of_log_eight_le hL).le hnN 3]
      exact Scales.ExteriorHierarchyCoarseSums.hessian_mass_sum_le hq hL n (N-n)
    _ = _ := by ring

theorem norm_bounds {T q L δ r : ℝ} (hT : 0 ≤ T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hr : 0 < r)
    {N n : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    (hmargin : 2*r < δ*Scales.R L n)
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (b : Fin 4 → ℝ → Plane) (hb : ∀ j, ContinuousOn (b j) (Icc (0 : ℝ) T))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, b j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    let A := SourceExteriorNormIdentification.spatialNorm (2*r) b V
    let H := SourceExteriorNormIdentification.hessianNorm (2*r) b V
    let EH := 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
    let τ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) T)
    Integrable A τ ∧ Integrable H τ ∧ Integrable (fun t => H t^2) τ ∧
      (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t ∧ A t ≤ 64*Scales.h L^Scales.beta q ∧
        0 ≤ H t ∧ H t ≤ EH) ∧
      (∫ t in 0..T, A t) ≤ 64*Scales.h L^Scales.beta q*T ∧
      (∫ t in 0..T, H t) ≤ EH*T ∧ (∫ t in 0..T, H t^2) ≤ EH^2*T ∧
      (T ≤ 1 → IntervalIntegrable
        (fun t => A t+Scales.d q L n*H t+Scales.tau q L n*(Scales.d q L n)^2*H t^2) volume 0 T ∧
        (∫ t in 0..T, A t+Scales.d q L n*H t+Scales.tau q L n*(Scales.d q L n)^2*H t^2) ≤
          65856*Scales.h L^Scales.beta q) := by
  let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let A := SourceExteriorNormIdentification.spatialNorm (2*r) b V
  let H := SourceExteriorNormIdentification.hessianNorm (2*r) b V
  let EH := 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
  have hProps := PhysicalHierarchySourceSpatialNormC0.properties hT hL hδ hδmax hr q N n ε
    hmargin hZ b hb hlocal hflow μ μ₀ htr h1 hTop hcarrier
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr k hk j t ht) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
  have hE : 0 < Scales.h L^Scales.beta q := Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hRP : 0 < Scales.R L n^(Scales.nu q-3) := Real.rpow_pos_of_pos (Scales.R_pos L n) _
  have hEH : 0 ≤ EH := by dsimp only [EH]; positivity
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j t) (2*r)) :
      ‖spatialJacobian (Function.uncurry V) (t,x)‖ ≤ 64*Scales.h L^Scales.beta q ∧
        ‖spatialHessian (Function.uncurry V) (t,x)‖ ≤ EH := by
    have htri := dist_triangle x (b j t) (Z t+(Scales.R L n : Plane))
    have hxb := Metric.mem_closedBall.mp hx
    have hbZ := Metric.mem_closedBall.mp (hlocal t ht j)
    have hxU : x ∈ Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n) := by
      change dist x (Z t+(Scales.R L n : Plane)) < 2*δ*Scales.R L n
      linarith
    exact ⟨(HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ hδmax hnN ε hε
      (fun k l => μ k l t) (Z t) x (fun k hk l => (hp t ht k hk l).1)
      (fun k hk l => (hp t ht k hk l).2.1) (fun k hk l => (hp t ht k hk l).2.2.trans (hmass k hk l))
      (hcarrier t ht) (Metric.ball_subset_closedBall hxU)).2.2,
      hessian_bound_all_indices hq hL hδ hδmax hnN ε hε (fun k l => μ k l t) (Z t) x
        (fun k hk l => (hp t ht k hk l).1) (fun k hk l => (hp t ht k hk l).2.1)
        (fun k hk l => (hp t ht k hk l).2.2.trans (hmass k hk l)) (hcarrier t ht) hxU⟩
  have hBounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ A t ∧ A t ≤ 64*Scales.h L^Scales.beta q ∧ 0 ≤ H t ∧ H t ≤ EH := by
    have hN : MeasurableSet (SourceExteriorNormIdentification.neighborhood (2*r) b t) :=
      (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet
    have hRawA := eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_mem (μ := (volume : Measure Plane)) hN).mono (fun x hx => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact (hPoint t ht j x (Metric.ball_subset_closedBall hj)).1))
    have hRawH := eLpNormEssSup_le_of_ae_bound
      (f := fun x => spatialHessian (Function.uncurry V) (t,x))
      ((ae_restrict_mem (μ := (volume : Measure Plane)) hN).mono (fun x hx => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact (hPoint t ht j x (Metric.ball_subset_closedBall hj)).2))
    rw [←eLpNorm_exponent_top] at hRawA hRawH
    refine ⟨ENNReal.toReal_nonneg,?_,ENNReal.toReal_nonneg,?_⟩
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRawA).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRawH).trans_eq (ENNReal.toReal_ofReal hEH)
  have hAI : IntervalIntegrable A volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hProps.2.2.1
  have hHI : IntervalIntegrable H volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hProps.2.2.2.1
  have hH2I : IntervalIntegrable (fun t => H t^2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hProps.2.2.2.2.1
  have hIntA := intervalIntegral.integral_mono_ae_restrict hT hAI intervalIntegrable_const
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => (hBounds t ht).2.1))
  have hIntH := intervalIntegral.integral_mono_ae_restrict hT hHI intervalIntegrable_const
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => (hBounds t ht).2.2.2))
  have hIntH2 := intervalIntegral.integral_mono_ae_restrict hT hH2I intervalIntegrable_const
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht =>
      pow_le_pow_left₀ (hBounds t ht).2.2.1 (hBounds t ht).2.2.2 2))
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hIntA hIntH hIntH2
  refine ⟨hProps.2.2.1,hProps.2.2.2.1,hProps.2.2.2.2.1,hBounds,
    hIntA.trans_eq (mul_comm _ _),hIntH.trans_eq (mul_comm _ _),hIntH2.trans_eq (mul_comm _ _),?_⟩
  intro hT1
  have hCost := Scales.ExteriorClockCosts.integrated_cost_bound (CA := 64) (CB := 0) (CH := 256)
    (A := A) (B := fun _ => 0) (H := H) hq (Scales.L_pos_of_log_eight_le hL).le n hT
    (by simpa only [sub_zero] using hT1) (by norm_num) (by norm_num) (by norm_num)
    hProps.2.2.1.aestronglyMeasurable aestronglyMeasurable_const hProps.2.2.2.1.aestronglyMeasurable
    (fun t ht => ⟨(hBounds t ht).1,le_rfl,(hBounds t ht).2.2.1⟩)
    (fun t ht => ⟨(hBounds t ht).2.1,by simp,(hBounds t ht).2.2.2⟩)
  norm_num only [Scales.ExteriorClockCosts.physicalCost,mul_zero,add_zero,
    show (64 : ℝ)+0+256+256^2=65856 by norm_num] at hCost
  exact hCost

end EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
