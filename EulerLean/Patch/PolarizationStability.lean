import EulerLean.Patch.Polarization
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Stability of actual affine polarization

The single-step polarization from `Polarization.lean` preserves a global
Lipschitz constant and contracts L1 distance. The ball-kernel pair-distance
functional is genuinely continuous in L1, with a quantitative bound proved
from integrable product majorants. These are prerequisites for the Riesz
rearrangement argument on PDF p.75, not an assertion that an arbitrary
polarization sequence converges to a radial function or to a disk.
-/

noncomputable section
namespace EulerLean.Patch.PolarizationStability

open Set MeasureTheory Metric Filter
open Polarization
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Sorting two real pairs is a contraction for their sum of absolute differences. -/
theorem sorted_abs_sub_le (a b d f : ℝ) :
    |max a b - max d f| + |min a b - min d f| ≤ |a - d| + |b - f| := by
  have hmax := abs_sub_le (max a b) (max d b) (max d f)
  have hmin := abs_sub_le (min a b) (min d b) (min d f)
  have hfirst : |max a b - max d b| + |min a b - min d b| = |a - d| :=
    abs_sub_sup_add_abs_sub_inf a d b
  have hsecond : |max d b - max d f| + |min d b - min d f| = |b - f| := by
    simpa only [max_comm d, min_comm d] using abs_sub_sup_add_abs_sub_inf b f d
  linarith

/-- Across the affine line, reflecting one endpoint only shortens the distance. -/
theorem dist_reflection_le_of_opposite (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {x y : Plane} (hx : x ∈ halfPlane e c) (hy : y ∉ halfPlane e c) :
    dist x (reflection e c y) ≤ dist x y := by
  simpa only [reflection_involutive] using
    dist_le_dist_reflection e c hx (reflection_mem_of_not_mem e c hy)

/-- Selecting either value in each pair remains controlled across opposite sides. -/
theorem dist_max_min_le_of_four_bounds {a b d f D : ℝ}
    (had : dist a d ≤ D) (haf : dist a f ≤ D)
    (hbd : dist b d ≤ D) (hbf : dist b f ≤ D) :
    dist (max a b) (min d f) ≤ D := by
  rcases le_total a b with hab | hba <;> rcases le_total d f with hdf | hfd
  · simpa only [max_eq_right hab, min_eq_left hdf] using hbd
  · simpa only [max_eq_right hab, min_eq_right hfd] using hbf
  · simpa only [max_eq_left hba, min_eq_left hdf] using had
  · simpa only [max_eq_left hba, min_eq_right hfd] using haf

/-- Actual polarization preserves the SAME global Lipschitz constant.
The across-line case uses the four true endpoint distances; no regularity or
agreement on the reflecting line is assumed. Nonnegativity is unnecessary. -/
theorem lipschitzWith_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ : Plane → ℝ} {K : ℝ≥0} (hμ : LipschitzWith K μ) :
    LipschitzWith K (polarized e c μ) := by
  have hσ : LipschitzWith K (fun z => μ (reflection e c z)) := by
    simpa only [mul_one, Function.comp_def] using hμ.comp (reflection_isometry e c).lipschitz
  have hmax : LipschitzWith K (fun z => max (μ z) (μ (reflection e c z))) := by
    simpa only [max_self] using hμ.max hσ
  have hmin : LipschitzWith K (fun z => min (μ z) (μ (reflection e c z))) := by
    simpa only [max_self] using hμ.min hσ
  have hop (x y : Plane) (hx : x ∈ halfPlane e c) (hy : y ∉ halfPlane e c) :
      dist (polarized e c μ x) (polarized e c μ y) ≤ (K : ℝ) * dist x y := by
    simp only [polarized, if_pos hx, if_neg hy]
    have hd := dist_reflection_le_of_opposite e c hx hy
    apply dist_max_min_le_of_four_bounds
    · exact hμ.dist_le_mul x y
    · exact (hμ.dist_le_mul x (reflection e c y)).trans
        (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
    · exact (hμ.dist_le_mul (reflection e c x) y).trans
        (mul_le_mul_of_nonneg_left (by rwa [dist_reflection_left]) K.coe_nonneg)
    · simpa only [(reflection_isometry e c).dist_eq] using
        hμ.dist_le_mul (reflection e c x) (reflection e c y)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ halfPlane e c <;> by_cases hy : y ∈ halfPlane e c
  · simpa only [polarized, if_pos hx, if_pos hy] using hmax.dist_le_mul x y
  · exact hop x y hx hy
  · simpa only [dist_comm] using hop y x hy hx
  · simpa only [polarized, if_neg hx, if_neg hy] using hmin.dist_le_mul x y

/-- The two-point L1 contraction inequality on every actual reflection orbit. -/
theorem polarized_pair_abs_sub_le (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    (μ ν : Plane → ℝ) (z : Plane) :
    |polarized e c μ z - polarized e c ν z| +
        |polarized e c μ (reflection e c z) - polarized e c ν (reflection e c z)| ≤
      |μ z - ν z| + |μ (reflection e c z) - ν (reflection e c z)| := by
  have hi (x : Plane) (hx : x ∈ halfPlane e c) :
      |polarized e c μ x - polarized e c ν x| +
          |polarized e c μ (reflection e c x) - polarized e c ν (reflection e c x)| ≤
        |μ x - ν x| + |μ (reflection e c x) - ν (reflection e c x)| := by
    rw [polarized_of_mem e c μ hx, polarized_of_mem e c ν hx,
      polarized_reflection_of_mem e c μ hx, polarized_reflection_of_mem e c ν hx]
    exact sorted_abs_sub_le _ _ _ _
  by_cases hz : z ∈ halfPlane e c
  · exact hi z hz
  · simpa only [reflection_involutive, add_comm] using
      hi (reflection e c z) (reflection_mem_of_not_mem e c hz)

/-- Genuine L1 contraction, after integrability of all four terms is established. -/
theorem integral_abs_sub_polarized_le (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ ν : Plane → ℝ} (hμ : MemLp μ 1 volume) (hν : MemLp ν 1 volume) :
    (∫ z : Plane, |polarized e c μ z - polarized e c ν z|) ≤ ∫ z : Plane, |μ z - ν z| := by
  have hp : Integrable (fun z => |polarized e c μ z - polarized e c ν z|) volume :=
    (memLp_one_iff_integrable.mp ((memLp_polarized e c hμ).sub (memLp_polarized e c hν))).abs
  have hi : Integrable (fun z => |μ z - ν z|) volume :=
    (memLp_one_iff_integrable.mp (hμ.sub hν)).abs
  have hσ := reflection_measurePreserving e c
  have hps : Integrable (fun z => |polarized e c μ (reflection e c z) -
      polarized e c ν (reflection e c z)|) volume := hσ.integrable_comp_of_integrable hp
  have his : Integrable (fun z => |μ (reflection e c z) - ν (reflection e c z)|) volume :=
    hσ.integrable_comp_of_integrable hi
  have h := integral_mono (hp.add hps) (hi.add his) (polarized_pair_abs_sub_le e c μ ν)
  have hm := (reflectionHomeomorph e c).measurableEmbedding
  simp only [Pi.add_apply] at h
  rw [integral_add hp hps, integral_add hi his,
    hσ.integral_comp hm (fun z => |polarized e c μ z - polarized e c ν z|),
    hσ.integral_comp hm (fun z => |μ z - ν z|)] at h
  linarith

/-- The L1 contraction in the actual finite `eLpNorm.toReal` values. -/
theorem eLpNorm_one_sub_polarized_le (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ ν : Plane → ℝ} (hμ : MemLp μ 1 volume) (hν : MemLp ν 1 volume) :
    (eLpNorm (fun z => polarized e c μ z - polarized e c ν z) 1 volume).toReal ≤
      (eLpNorm (fun z => μ z - ν z) 1 volume).toReal := by
  have hpn := Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal
    ((memLp_polarized e c hμ).sub (memLp_polarized e c hν))
  have hdn := Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal (hμ.sub hν)
  simp only [Real.norm_eq_abs, Pi.sub_def] at hpn hdn
  rw [← hpn, ← hdn]
  exact integral_abs_sub_polarized_le e c hμ hν

/-- Actual product majorant for the difference of the two distance densities. -/
theorem abs_pairDensity_sub_le (μ ν : Plane → ℝ) (r : ℝ) (q : Plane × Plane) :
    |DistanceDistribution.pairDensity μ r q - DistanceDistribution.pairDensity ν r q| ≤
      |μ q.1 - ν q.1| * |μ q.2| + |ν q.1| * |μ q.2 - ν q.2| := by
  by_cases hq : q ∈ DistanceDistribution.pairSet r
  · simp only [DistanceDistribution.pairDensity, indicator_of_mem hq]
    calc
      _ = |(μ q.1 - ν q.1) * μ q.2 + ν q.1 * (μ q.2 - ν q.2)| := by congr 1; ring
      _ ≤ |(μ q.1 - ν q.1) * μ q.2| + |ν q.1 * (μ q.2 - ν q.2)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  · simp only [DistanceDistribution.pairDensity, indicator_of_notMem hq, sub_self, abs_zero]
    positivity

/-- The true ball-kernel functional is stable in L1 for arbitrary signed real
L1 functions, uniformly in radius. Product absolute integrability precedes Fubini. -/
theorem abs_distanceMass_sub_le {μ ν : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hν : MemLp ν 1 volume) (r : ℝ) :
    |DistanceDistribution.distanceMass μ r - DistanceDistribution.distanceMass ν r| ≤
      ((eLpNorm μ 1 volume).toReal + (eLpNorm ν 1 volume).toReal) *
        (eLpNorm (fun z => μ z - ν z) 1 volume).toReal := by
  have hiμ := memLp_one_iff_integrable.mp hμ
  have hiν := memLp_one_iff_integrable.mp hν
  have hid : Integrable (fun z => μ z - ν z) volume := hiμ.sub hiν
  have him1 := hid.abs.mul_prod hiμ.abs
  have him2 := hiν.abs.mul_prod hid.abs
  have hipμ := DistanceDistribution.integrable_pairDensity hμ r
  have hipν := DistanceDistribution.integrable_pairDensity hν r
  have hμnorm : (∫ z : Plane, |μ z|) = (eLpNorm μ 1 volume).toReal := by
    simpa only [Real.norm_eq_abs] using Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal hμ
  have hνnorm : (∫ z : Plane, |ν z|) = (eLpNorm ν 1 volume).toReal := by
    simpa only [Real.norm_eq_abs] using Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal hν
  have hdnorm : (∫ z : Plane, |μ z - ν z|) =
      (eLpNorm (fun z => μ z - ν z) 1 volume).toReal := by
    simpa only [Real.norm_eq_abs, Pi.sub_def] using
      Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal (hμ.sub hν)
  calc
    _ = |∫ q : Plane × Plane, (DistanceDistribution.pairDensity μ r q -
        DistanceDistribution.pairDensity ν r q) ∂(volume.prod volume)| := by
      rw [integral_sub hipμ hipν]
      rfl
    _ ≤ ∫ q : Plane × Plane, |DistanceDistribution.pairDensity μ r q -
        DistanceDistribution.pairDensity ν r q| ∂(volume.prod volume) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun q : Plane × Plane => DistanceDistribution.pairDensity μ r q -
          DistanceDistribution.pairDensity ν r q)
    _ ≤ ∫ q : Plane × Plane, (|μ q.1 - ν q.1| * |μ q.2| +
        |ν q.1| * |μ q.2 - ν q.2|) ∂(volume.prod volume) :=
      integral_mono (hipμ.sub hipν).abs (him1.add him2) (abs_pairDensity_sub_le μ ν r)
    _ = _ := by
      have he := integral_add him1 him2
      rw [he, integral_prod_mul (fun z : Plane => |μ z - ν z|) (fun z : Plane => |μ z|),
        integral_prod_mul (fun z : Plane => |ν z|) (fun z : Plane => |μ z - ν z|),
        hμnorm, hνnorm, hdnorm]
      ring


/-- A primary Arzela-Ascoli consequence: a uniformly bounded real family with
one actual Lipschitz constant has compact closure on a compact metric domain. -/
theorem isCompact_closure_of_lipschitz_bound {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    (K : ℝ≥0) (M : ℝ) (A : Set (α →ᵇ ℝ))
    (hLip : ∀ f ∈ A, LipschitzWith K f)
    (hBound : ∀ f ∈ A, ∀ x, |f x| ≤ M) : IsCompact (closure A) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A
  · intro f x hf
    exact abs_le.mp (hBound f hf x)
  · refine equicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r) ?_ _ ?_
    · simpa using (tendsto_const_nhds.mul tendsto_id :
        Filter.Tendsto (fun r : ℝ => (K : ℝ) * r) (nhds 0) (nhds ((K : ℝ) * 0)))
    · intro x y f
      exact (hLip f.val f.property).dist_le_mul x y

/-- The actual finite polarization orbit, with arbitrary affine lines. -/
def finitePolarization (μ : Plane → ℝ) : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ) → Plane → ℝ
  | [] => μ
  | h :: hs => polarized h.1 h.2 (finitePolarization μ hs)

theorem lipschitzWith_finitePolarization {μ : Plane → ℝ} {K : ℝ≥0}
    (hμ : LipschitzWith K μ) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    LipschitzWith K (finitePolarization μ l) := by
  induction l with
  | nil => exact hμ
  | cons h l ih => exact lipschitzWith_polarized h.1 h.2 ih

/-- A common pointwise bound is preserved by every actual max/min selection. -/
theorem abs_polarized_le (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) {μ : Plane → ℝ} {M : ℝ}
    (hμ : ∀ z, |μ z| ≤ M) (z : Plane) : |polarized e c μ z| ≤ M := by
  by_cases hz : z ∈ halfPlane e c <;>
    rcases le_total (μ z) (μ (reflection e c z)) with h | h
  · simpa only [polarized, if_pos hz, max_eq_right h] using hμ (reflection e c z)
  · simpa only [polarized, if_pos hz, max_eq_left h] using hμ z
  · simpa only [polarized, if_neg hz, min_eq_left h] using hμ z
  · simpa only [polarized, if_neg hz, min_eq_right h] using hμ (reflection e c z)

theorem abs_finitePolarization_le {μ : Plane → ℝ} {M : ℝ}
    (hμ : ∀ z, |μ z| ≤ M) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) (z : Plane) :
    |finitePolarization μ l z| ≤ M := by
  induction l generalizing z with
  | nil => exact hμ z
  | cons h l ih => exact abs_polarized_le h.1 h.2 ih z

/-- Restrict an actual finite polarization to the common compact physical ball. -/
def restrictedFinitePolarization (R : ℝ) {μ : Plane → ℝ} {K : ℝ≥0}
    (hμ : LipschitzWith K μ) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    Metric.closedBall (0 : Plane) R →ᵇ ℝ := by
  letI := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) R)
  exact BoundedContinuousFunction.mkOfCompact ⟨fun z => finitePolarization μ l z,
    (lipschitzWith_finitePolarization hμ l).continuous.comp continuous_subtype_val⟩

/-- Genuine compact closure of the FULL finite-polarization orbit restricted to
one fixed ball. No convergence, radiality, or maximizing property is assumed. -/
theorem isCompact_closure_restricted_orbit (R : ℝ) {μ : Plane → ℝ} {K : ℝ≥0}
    (hμ : LipschitzWith K μ) {M : ℝ} (hBound : ∀ z, |μ z| ≤ M) :
    IsCompact (closure (Set.range (restrictedFinitePolarization R hμ))) := by
  let := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) R)
  apply isCompact_closure_of_lipschitz_bound K M
  · rintro f ⟨l, rfl⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (lipschitzWith_finitePolarization hμ l).dist_le_mul x.val y.val
  · rintro f ⟨l, rfl⟩ x
    exact abs_finitePolarization_le hBound l x


/-- The actual finite orbit retains every genuine initial Lp membership. -/
theorem memLp_finitePolarization {μ : Plane → ℝ} {p : ℝ≥0∞}
    (hμ : MemLp μ p volume) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    MemLp (finitePolarization μ l) p volume := by
  induction l with
  | nil => exact hμ
  | cons h l ih => exact memLp_polarized h.1 h.2 ih

/-- Every finite polarization is equimeasurable with the SAME initial function. -/
theorem map_finitePolarization {μ : Plane → ℝ} {p : ℝ≥0∞}
    (hμ : MemLp μ p volume) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    Measure.map (finitePolarization μ l) volume = Measure.map μ volume := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    change Measure.map (polarized h.1 h.2 (finitePolarization μ l)) volume = _
    rw [map_polarized h.1 h.2 (memLp_finitePolarization hμ l), ih]

/-- Actual distance masses increase along every finite polarization list. -/
theorem distanceMass_le_finitePolarization {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) (r : ℝ) :
    DistanceDistribution.distanceMass μ r ≤
      DistanceDistribution.distanceMass (finitePolarization μ l) r := by
  induction l with
  | nil => exact le_rfl
  | cons h l ih =>
    exact ih.trans (distanceMass_le_polarized h.1 h.2 (memLp_finitePolarization hμ l) r)

theorem ae_finitePolarization_nonneg {μ : Plane → ℝ}
    (hμ : ∀ᵐ z ∂volume, 0 ≤ μ z) (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    ∀ᵐ z ∂volume, 0 ≤ finitePolarization μ l z := by
  induction l with
  | nil => exact hμ
  | cons h l ih => exact ae_polarized_nonneg h.1 h.2 ih

/-- For preferred half-planes containing the origin, all actual finite iterates
share the original essential support ball. Thus restriction loses no mass. -/
theorem ae_support_finitePolarization {μ : Plane → ℝ}
    (hμ : ∀ᵐ z ∂volume, 0 ≤ μ z) {R : ℝ}
    (hs : ∀ᵐ z ∂volume, z ∉ Metric.closedBall 0 R → μ z = 0)
    (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) (hl : ∀ h ∈ l, 0 ≤ h.2) :
    ∀ᵐ z ∂volume, z ∉ Metric.closedBall 0 R → finitePolarization μ l z = 0 := by
  revert hl
  induction l with
  | nil => intro _; exact hs
  | cons h l ih =>
    intro hl
    apply ae_support_polarized h.1 (hl h (by simp)) (ae_finitePolarization_nonneg hμ l)
    exact ih (fun j hj => hl j (List.mem_cons_of_mem h hj))

/-- The contraction persists for a common finite polarization list. -/
theorem integral_abs_sub_finitePolarization_le {μ ν : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hν : MemLp ν 1 volume)
    (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    (∫ z : Plane, |finitePolarization μ l z - finitePolarization ν l z|) ≤
      ∫ z : Plane, |μ z - ν z| := by
  induction l with
  | nil => exact le_rfl
  | cons h l ih => exact
      (integral_abs_sub_polarized_le h.1 h.2 (memLp_finitePolarization hμ l)
        (memLp_finitePolarization hν l)).trans ih


/-- For an actual compactly supported Lipschitz density, the bound needed for
Arzela-Ascoli is derived from its genuine compact range. -/
theorem isCompact_closure_restricted_orbit_of_hasCompactSupport (R : ℝ)
    {μ : Plane → ℝ} {K : ℝ≥0} (hμ : LipschitzWith K μ) (hc : HasCompactSupport μ) :
    IsCompact (closure (Set.range (restrictedFinitePolarization R hμ))) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hμ.continuous
  exact isCompact_closure_restricted_orbit R hμ
    (fun z => by simpa only [Real.norm_eq_abs] using hM z)

end EulerLean.Patch.PolarizationStability
