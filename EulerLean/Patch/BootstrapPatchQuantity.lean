import EulerLean.Patch.SourcePhysicalConcentrationScaling
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Patch.HierarchySourceArcConcentrationC1

/-!
# The physical four-term patch quantity of Definition 4.1

The radius is the actual supremum on the essential support of a positive
patch. The variance and twenty-fourth moment use physical coordinates.
Only the self-energy deficit uses the dilated density. Restarting a stage
retains the physical elapsed age of the original disk.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPatchQuantity
open Set MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic SourceEssentialSupport
open scoped ENNReal

def supportRadius (μ : Plane → ℝ) : ℝ :=
  sSup ((fun x : Plane => ‖x - center μ‖) '' essentialSupport μ)

def moment24 (μ : Plane → ℝ) : ℝ := ∫ x : Plane, μ x * ‖x - center μ‖ ^ 24

def quantity (d η age : ℝ) (μ : Plane → ℝ) : ℝ :=
  max (variance μ / (d*η)^2)
    (max (deficit η (density d 1 μ) / η^2)
      (max (moment24 μ / (d^24 * (η*(1+age))^8))
        (supportRadius μ / (d * SupportScale.polynomialRadius η age))))

theorem radius_le_iff {μ : Plane → ℝ} (hc : IsCompact (essentialSupport μ))
    (hn : (essentialSupport μ).Nonempty) (r : ℝ) :
    supportRadius μ ≤ r ↔ essentialSupport μ ⊆ Metric.closedBall (center μ) r := by
  have hcont : Continuous (fun x : Plane => ‖x - center μ‖) := (continuous_id.sub continuous_const).norm
  rw [supportRadius, csSup_le_iff (hc.image hcont).bddAbove (hn.image _)]
  simp only [forall_mem_image, Metric.mem_closedBall, dist_eq_norm, subset_def]

theorem le_iff {d η age C : ℝ} (hd : 0 < d) (hη : 0 < η) (hage : 0 ≤ age)
    {μ : Plane → ℝ} (hc : IsCompact (essentialSupport μ)) (hn : (essentialSupport μ).Nonempty) :
    quantity d η age μ ≤ C ↔
      variance μ ≤ C * (d*η)^2 ∧ deficit η (density d 1 μ) ≤ C * η^2 ∧
      moment24 μ ≤ C * (d^24 * (η*(1+age))^8) ∧
      essentialSupport μ ⊆ Metric.closedBall (center μ) (C * (d * SupportScale.polynomialRadius η age)) := by
  have hbase : 0 < 1 + age := by linarith
  have hr : 0 < SupportScale.polynomialRadius η age :=
    mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos hbase _)
  simp only [quantity, max_le_iff, div_le_iff₀ (sq_pos_of_pos (mul_pos hd hη)),
    div_le_iff₀ (sq_pos_of_pos hη),
    div_le_iff₀ (mul_pos (pow_pos hd 24) (pow_pos (mul_pos hη hbase) 8)),
    div_le_iff₀ (mul_pos hd hr), radius_le_iff hc hn]

theorem of_normalized {d η age C : ℝ} (hd : 0 < d) (hη : 0 < η) (hage : 0 ≤ age)
    {μ : Plane → ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ x) (hmass : (∫ x, μ x) = 1)
    {b : Plane} {r : ℝ} (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b r → μ x = 0)
    (hv : variance (density d 1 μ) ≤ C * η^2) (hD : deficit η (density d 1 μ) ≤ C * η^2)
    (hm : moment24 (density d 1 μ) ≤ C * (η*(1+age))^8)
    (hcar : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (density d 1 μ)) (C * SupportScale.polynomialRadius η age) →
        density d 1 μ x = 0) :
    Integrable (fun x : Plane => μ x * ‖x - center μ‖^24) volume ∧ quantity d η age μ ≤ C := by
  obtain ⟨_, _, _, _, hv', hI, _, hm', hcar'⟩ :=
    SourcePhysicalConcentrationScaling.bounds_of_normalized hd hTop hs hpos C η age hv hm hcar
  have hc := isCompact_essentialSupport h1.aestronglyMeasurable (isCompact_closedBall b r) hs
  have hn := nonempty_essentialSupport h1 hpos hmass
  rw [le_iff hd hη hage hc hn]
  refine ⟨hI, hv', hD, ?_, ?_⟩
  · simpa only [moment24, mul_assoc] using hm'
  · simpa only [mul_left_comm C d, mul_assoc] using
      support_subset_closed h1.aestronglyMeasurable Metric.isClosed_closedBall hcar'

/-- A bounded compact-stage concentration at a restarted clock produces the
printed physical quantity at the original age, including the restart endpoint. -/
theorem on_stage {d η τ tin S r C : ℝ} (hd : 0 < d) (hη : 0 < η) (hτ : 0 < τ) (htin : 0 ≤ tin)
    (μ : Fin 4 → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (hstage : HierarchySourceArcConcentrationC1.Concentration η r C (tin/τ) S
      (SourceNormalizationExteriorC1.components tin τ d μ) u)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) S) (i : Fin 4)
    (h1 : MemLp (μ i (tin+τ*s)) 1 volume) (hTop : MemLp (μ i (tin+τ*s)) ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i (tin+τ*s) x)
    (hmass : (∫ x, μ i (tin+τ*s) x) = 1)
    {b : Plane} {R : ℝ} (hcar : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b R → μ i (tin+τ*s) x = 0) :
    quantity d η ((tin+τ*s)/τ) (μ i (tin+τ*s)) ≤ C := by
  have hclock : (tin + τ*s)/τ = tin/τ + s := by field_simp
  rw [hclock]
  obtain ⟨hv, hD, hsum, _, _, hm, hrad, _, _⟩ := hstage.1 s hs i
  simp only [SourceNormalizationExteriorC1.components, SourceNormalizationJetsC1.time,
    ClusterCorrectedTransport.centers] at hv hD hsum hm hrad
  exact (of_normalized hd hη (add_nonneg (div_nonneg htin hτ.le) hs.1) h1 hTop hpos hmass hcar
    (by linarith only [hD, hsum]) (by linarith only [hv, hsum])
    (by simpa only [moment24, add_assoc] using hm) hrad).2

end EulerLean.Patch.BootstrapPatchQuantity
