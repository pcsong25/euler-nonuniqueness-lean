import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Finite time grids and genuine Cauchy-in-measure of whole curves

Compactness provides one finite time grid for each tolerance and fixed common
Lipschitz constant, before any two curves or labels are selected. A discrepancy
in the actual uniform metric forces a discrepancy at a grid point. The finite
union measure bound therefore upgrades uniform-in-time Cauchy-in-measure of
evaluations to Cauchy-in-measure of the SAME whole continuous curves.

Only a.e. common Lipschitz control is required, with its quantifier before all
times. No path-space measurability, limiting curve, MP, inverse or ODE is assumed
or concluded. Genuine measurable curve selection and complete L1 convergence
are separate steps. The measure estimate uses outer measure and does not need
an unproved measurability assertion for the uniform discrepancy set.
-/

noncomputable section
namespace EulerLean.LipschitzCurveCauchy
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

variable {I E α : Type*} [PseudoMetricSpace I] [CompactSpace I] [MetricSpace E]

theorem exists_grid {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ s : Finset I, ∀ f g : C(I,E), LipschitzWith L.toNNReal f →
      LipschitzWith L.toNNReal g →
      (∀ t ∈ s, dist (f t) (g t) ≤ ε/2) → dist f g ≤ ε := by
  classical
  let r : ℝ := ε/(4*(L+1))
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨s,_,hs,hcover⟩ := isCompact_univ.finite_cover_balls (X:=I) hr
  refine ⟨hs.toFinset,fun f g hf hg hfg ↦ ?_⟩
  apply (ContinuousMap.dist_le hε.le).mpr
  intro t
  obtain ⟨u,hu,htu⟩ := mem_iUnion₂.mp (hcover (mem_univ t))
  have htu' : dist t u ≤ r := (mem_ball.mp htu).le
  have hfu : dist (f t) (f u) ≤ L*r := by
    exact (hf.dist_le_mul t u).trans (by rw [Real.coe_toNNReal _ hL]; gcongr)
  have hgu : dist (g u) (g t) ≤ L*r := by
    exact (hg.dist_le_mul u t).trans (by rw [Real.coe_toNNReal _ hL,dist_comm u t]; gcongr)
  have hmid := hfg u (hs.mem_toFinset.mpr hu)
  have hquad : L*r ≤ ε/4 := by
    calc
      _ ≤ (L+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = _ := by dsimp only [r]; field_simp
  exact (dist_triangle4 (f t) (f u) (g u) (g t)).trans (by linarith)

theorem cauchy_in_measure [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → C(I,E)} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ n, ∀ᵐ x ∂μ, LipschitzWith L.toNNReal (F n x))
    (hc : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t : I,
      μ {x | ε < dist (F n x t) (F m x t)} < ENNReal.ofReal η) :
    ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      μ {x | ε < dist (F n x) (F m x)} < ENNReal.ofReal η := by
  classical
  intro ε hε η hη
  obtain ⟨s,hs⟩ := exists_grid (I:=I) (E:=E) hL hε
  let γ : ℝ := η/((s.card:ℝ)+1)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε) γ hγ
  refine ⟨N,fun n hn m hm ↦ ?_⟩
  let A : I → Set α := fun t ↦ {x | ε/2 < dist (F n x t) (F m x t)}
  have hsub : {x | ε < dist (F n x) (F m x)} ≤ᵐ[μ] ⋃ t ∈ s, A t := by
    filter_upwards [hLip n,hLip m] with x hx hy
    intro hbad
    by_contra hout
    have hgrid : ∀ t ∈ s, dist (F n x t) (F m x t) ≤ ε/2 := by
      intro t ht
      exact le_of_not_gt (fun h ↦ hout (mem_iUnion₂.mpr ⟨t,ht,h⟩))
    exact (not_lt_of_ge (hs (F n x) (F m x) hx hy hgrid)) hbad
  calc
    μ {x | ε < dist (F n x) (F m x)} ≤ μ (⋃ t ∈ s, A t) := measure_mono_ae hsub
    _ ≤ ∑ t ∈ s, μ (A t) := measure_biUnion_finset_le s A
    _ ≤ ∑ _t ∈ s, ENNReal.ofReal γ := Finset.sum_le_sum (fun t _ ↦ (hN n hn m hm t).le)
    _ = ENNReal.ofReal ((s.card:ℝ)*γ) := by simp [ENNReal.ofReal_mul,Finset.sum_const,nsmul_eq_mul]
    _ < ENNReal.ofReal η := by
      apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
      dsimp only [γ]
      have : 0 < (s.card:ℝ)+1 := by positivity
      rw [← mul_div_assoc,div_lt_iff₀ this]
      nlinarith

end EulerLean.LipschitzCurveCauchy
