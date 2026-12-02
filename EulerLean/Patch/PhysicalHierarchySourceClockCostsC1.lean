import EulerLean.Patch.PhysicalHierarchySourceMaterialNormC1
import EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
import EulerLean.Scales.ExteriorClockCostsAE

/-!
# Actual full source concentration cost on the original physical clock

Source PDF pp.24,30--32, (4.4). SAME canonical-total RLF/transport and
INITIAL signed finite partition/probability data derive actual closed
centroid continuity and current source certificates. Honest stopped
geometry puts ALL receiving closed2r balls in the actual doubled
configuration tube. The remote field excludes the ENTIRE observed index.

The actual literal A/H bounds come from the closed spatial producer;
the actual literal FULL independent frozen-i/receiving-j B comes from
the material producer ONLY on interior time, with physical weights
Gamma_n*epsilon. Null endpoints transfer its bounds almost everywhere.
All coefficients gain genuine L1 before the full FOUR-term cost and its
cutoff-independent (65856+131072/c)*h^beta integral estimate.

Every contained physical prefix retains the ORIGINAL functions and tin.
Genuine prefix integrability and monotonicity precede the exact change
to s=(t-tin)/tau. No potentially large normalized duration is used as
physical length. This is a scalar normalized-cost identity, not an
identification of normalized spatial norms or a moving-frame PDE.

P=univ/all four modeled points is retained. Pair applications/all-history
suprema, endpoint material jets or caps, joint time infinity, rotation or
source-defect budgets, normalized unit strengths and simultaneous stopped
finite-family construction are separate obligations. No current norm,
centroid jet, desired material estimate or transport oracle is assumed.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchySourceClockCostsC1
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport
open scoped ENNReal Topology

/-- Original transported data give the literal four-term source cost
and its bound, including exact scalar clock conversion on every contained
physical subinterval. Material endpoint derivatives are never used. -/
theorem cost_bound {T q L δ c r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 2*r < δ*Scales.R L n)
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
    let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    let b := centers (μ n)
    let w := fun j => Scales.Gamma q L n*ε j
    let A := SourceExteriorNormIdentification.spatialNorm (2*r) b V
    let B := SourceExteriorNormIdentification.materialNorm (2*r) w b V
    let H := SourceExteriorNormIdentification.hessianNorm (2*r) b V
    let τ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) T)
    Integrable A τ ∧ Integrable B τ ∧ Integrable H τ ∧ Integrable (fun t => H t^2) τ ∧
      IntervalIntegrable (fun t => Scales.ExteriorClockCosts.physicalCost q L n (A t) (B t) (H t)) volume 0 T ∧
      (∫ t in 0..T,Scales.ExteriorClockCosts.physicalCost q L n (A t) (B t) (H t)) ≤
        (65856+131072/c)*Scales.h L^Scales.beta q ∧
      ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+Scales.tau q L n*S ≤ T →
        IntervalIntegrable (fun s => Scales.ExteriorClockCosts.normalizedCost q L n
          (A (tin+Scales.tau q L n*s)) (B (tin+Scales.tau q L n*s)) (H (tin+Scales.tau q L n*s))) volume 0 S ∧
        (∫ s in 0..S,Scales.ExteriorClockCosts.normalizedCost q L n
          (A (tin+Scales.tau q L n*s)) (B (tin+Scales.tau q L n*s)) (H (tin+Scales.tau q L n*s))) ≤
          (65856+131072/c)*Scales.h L^Scales.beta q := by
  let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let b := centers (μ n)
  let w := fun j => Scales.Gamma q L n*ε j
  let A := SourceExteriorNormIdentification.spatialNorm (2*r) b V
  let B := SourceExteriorNormIdentification.materialNorm (2*r) w b V
  let H := SourceExteriorNormIdentification.hessianNorm (2*r) b V
  have hb (j : Fin 4) : ContinuousOn (b j) (Icc (0 : ℝ) T) := by
    change ContinuousOn (TransportMoment.centroid (μ n j)) (Icc (0 : ℝ) T)
    have hh := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr n hnN j)
      (memLp_one_iff_integrable.mp (h1 n hnN j)) (hsupp n hnN j) (hμ n hnN j)
    simpa only [uIcc_of_le hT.le] using hh.2.1.continuousOn
  have hZC : ContinuousOn Z (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hZ.continuousOn
  have hSpatial := PhysicalHierarchySourceSpatialBounds.norm_bounds hT.le hq hL hScale hδ hδmax hr hnN ε hε
    hMargin hZC b hb hCenters hflow μ μ₀ htr h1 hTop hpos hmass hcarrier
  have hMaterial := PhysicalHierarchySourceMaterialNormC1.material_norm_data hT hq hL hScale hδ hδmax hc hc1 hr
    hnN hMargin ε hε hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ
    hcarrier hCenters hPoint hSame
  have hBae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      B t ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) := by
    have hh : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        B t ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun t ht => (hMaterial.2.2.2.2 t ht).2.2.1)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hNonneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      0 ≤ A t ∧ 0 ≤ B t ∧ 0 ≤ H t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨(hSpatial.2.2.2.1 t ht).1,ENNReal.toReal_nonneg,(hSpatial.2.2.2.1 t ht).2.2.1⟩
  have hBounds : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      A t ≤ 64*Scales.h L^Scales.beta q ∧ B t ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) ∧
        H t ≤ 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hBae] with t ht hb
    exact ⟨(hSpatial.2.2.2.1 t ht).2.1,hb,(hSpatial.2.2.2.1 t ht).2.2.2⟩
  have hCost := Scales.ExteriorClockCostsAE.integrated_cost_bound (CA := 64) (CB := 131072/c) (CH := 256)
    (A := A) (B := B) (H := H) hq (Scales.L_pos_of_log_eight_le hL).le n hT.le
    (by simpa only [sub_zero] using hT1) (by norm_num) (div_nonneg (by norm_num) hc.le) (by norm_num)
    hSpatial.1.aestronglyMeasurable hMaterial.2.1 hSpatial.2.1.aestronglyMeasurable hNonneg hBounds
  have hCostBound : (∫ t in 0..T,Scales.ExteriorClockCosts.physicalCost q L n (A t) (B t) (H t)) ≤
      (65856+131072/c)*Scales.h L^Scales.beta q := by
    convert hCost.2 using 1; ring
  refine ⟨hSpatial.1,hMaterial.2.2.1,hSpatial.2.1,hSpatial.2.2.1,hCost.1,hCostBound,?_⟩
  intro tin S htin hS hEnd
  have hab : tin ≤ tin+Scales.tau q L n*S :=
    le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L n).le hS)
  have hPrefix : IntervalIntegrable
      (fun t => Scales.ExteriorClockCosts.physicalCost q L n (A t) (B t) (H t))
      volume tin (tin+Scales.tau q L n*S) := hCost.1.mono_set (by
        rw [uIcc_of_le hab,uIcc_of_le hT.le]
        exact Icc_subset_Icc htin hEnd)
  have hLower (t : ℝ) : 0 ≤ Scales.ExteriorClockCosts.physicalCost q L n (A t) (B t) (H t) := by
    have hA : 0 ≤ A t := ENNReal.toReal_nonneg
    have hB : 0 ≤ B t := ENNReal.toReal_nonneg
    have hH : 0 ≤ H t := ENNReal.toReal_nonneg
    have hτ := (Scales.tau_pos q L n).le
    have hd := (Scales.d_pos q L n).le
    dsimp only [Scales.ExteriorClockCosts.physicalCost]
    positivity
  have hInt := intervalIntegral.integral_mono_interval htin hab hEnd (ae_of_all _ hLower) hCost.1
  have hNormalized := Scales.ExteriorClockCosts.normalized_integral_eq q L n A B H tin S hPrefix
  exact ⟨hNormalized.1,hNormalized.2.trans_le (hInt.trans hCostBound)⟩

end EulerLean.Patch.PhysicalHierarchySourceClockCostsC1
