import EulerLean.Patch.PositiveAdaptedMaximum

/-!
# Genuine clipped roots and their actual excursion jets

Source: the characteristic scalar comparison on PDF pp.79--80.
The clip is applied to the genuine smooth even power, so every label
path is AC even if it visits the moving centroid. Above a positive
barrier larger than the clip, the clipped radius equals the literal
radius on an actual neighborhood, and hence has its actual material jet.
No differentiability of a chosen maximizing label is asserted.
-/

noncomputable section
namespace EulerLean.Patch.ClippedScalarRadius

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar SupportRadiusMaterialRate
open scoped Topology NNReal

def clippedRoot (δ m : ℝ) : ℝ := (max (δ ^ 24) m) ^ (1 / 24 : ℝ)

theorem clippedRoot_pow {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    clippedRoot δ (r ^ 24) = max δ r := by
  by_cases hle : δ ≤ r
  · rw [clippedRoot, max_eq_right (pow_le_pow_left₀ hδ.le hle 24), max_eq_right hle]
    simpa only [Nat.cast_ofNat, one_div] using Real.pow_rpow_inv_natCast hr (by norm_num : (24 : ℕ) ≠ 0)
  · have hrev := le_of_not_ge hle
    rw [clippedRoot, max_eq_left (pow_le_pow_left₀ hr hrev 24), max_eq_left hrev]
    simpa only [Nat.cast_ofNat, one_div] using Real.pow_rpow_inv_natCast hδ.le (by norm_num : (24 : ℕ) ≠ 0)

theorem clippedRoot_ge {δ : ℝ} (hδ : 0 < δ) (m : ℝ) : δ ≤ clippedRoot δ m := by
  have hh := Real.rpow_le_rpow (pow_nonneg hδ.le 24) (le_max_left (δ ^ 24) m)
    (show (0 : ℝ) ≤ 1 / 24 by norm_num)
  have hroot : (δ ^ 24) ^ (1 / 24 : ℝ) = δ := by
    simpa only [Nat.cast_ofNat, one_div] using Real.pow_rpow_inv_natCast hδ.le (by norm_num : (24 : ℕ) ≠ 0)
  rwa [hroot] at hh

/-- There is genuine Lipschitz control on ANY bounded scalar range;
the constant is constructed from true root C1 calculus away from zero. -/
theorem exists_lipschitzOn_clippedRoot {δ : ℝ} (hδ : 0 < δ) (A B : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (clippedRoot δ) (Icc A B) := by
  let d := δ ^ 24
  have hd : 0 < d := pow_pos hδ _
  have hroot : ContDiffOn ℝ 1 (fun x : ℝ => x ^ (1 / 24 : ℝ)) (Icc d (max d B)) :=
    contDiffOn_id.rpow_const_of_ne (fun x hx => (hd.trans_le hx.1).ne')
  obtain ⟨L, hLip⟩ := hroot.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hmap : MapsTo (fun x : ℝ => max d x) (Icc A B) (Icc d (max d B)) :=
    fun _ hx => ⟨le_max_left _ _, max_le_max le_rfl hx.2⟩
  refine ⟨L, ?_⟩
  change LipschitzOnWith L (fun x : ℝ => (max d x) ^ (1 / 24 : ℝ)) (Icc A B)
  simpa only [Function.comp_def, mul_one, id_eq] using
    hLip.comp (LipschitzWith.id.const_max d).lipschitzOnWith hmap

/-- The clip is locally smooth strictly above its threshold; no C1
claim is made at the clipping corner. -/
theorem contDiffAt_clippedRoot {δ m : ℝ} (hδ : 0 < δ) (hm : δ ^ 24 < m) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (clippedRoot δ) m := by
  have hroot : ContDiffAt ℝ n (fun x : ℝ => x ^ (1 / 24 : ℝ)) m :=
    Real.contDiffAt_rpow_const_of_ne ((pow_pos hδ 24).trans hm).ne'
  apply hroot.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hm] with x hx
  exact congrArg (fun z : ℝ => z ^ (1 / 24 : ℝ)) (max_eq_right hx.le)

theorem absolutelyContinuous_clippedRoot {m : ℝ → ℝ} {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (hm : AbsolutelyContinuousOnInterval m 0 T) :
    AbsolutelyContinuousOnInterval (fun t => clippedRoot δ (m t)) 0 T := by
  have hmax : AbsolutelyContinuousOnInterval (fun t => max (δ ^ 24) (m t)) 0 T :=
    absolutelyContinuousOnInterval_comp_lipschitz hm (LipschitzWith.id.const_max (δ ^ 24))
  exact PositiveScalarMaximum.absolutelyContinuous_rpow_of_pos hT hmax
    (fun _ _ => (pow_pos hδ 24).trans_le (le_max_left _ _))

theorem radius_lt_of_barrier_lt {δ r B : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (hδB : δ ≤ B) (hB : B < clippedRoot δ (r ^ 24)) : B < r := by
  rw [clippedRoot_pow hδ hr] at hB
  rcases lt_max_iff.mp hB with hbad | hgood
  · exact False.elim ((not_lt_of_ge hδB) hbad)
  · exact hgood

/-- On a true positive excursion the clipped path agrees with the
literal radius on a neighborhood and inherits its actual derivative. -/
theorem hasDerivAt_clippedRoot_of_radius_jet {r : ℝ → ℝ} {q t δ B : ℝ}
    (hδ : 0 < δ) (hr : ∀ s, 0 ≤ r s) (hδB : δ ≤ B)
    (hB : B < clippedRoot δ (r t ^ 24)) (hjet : HasDerivAt r q t) :
    B < r t ∧ (fun s => clippedRoot δ (r s ^ 24)) =ᶠ[𝓝 t] r ∧
      HasDerivAt (fun s => clippedRoot δ (r s ^ 24)) q t := by
  have hBr := radius_lt_of_barrier_lt hδ (hr t) hδB hB
  have heq : (fun s => clippedRoot δ (r s ^ 24)) =ᶠ[𝓝 t] r := by
    filter_upwards [hjet.continuousAt.eventually (lt_mem_nhds (hδB.trans_lt hBr))] with s hs
    rw [clippedRoot_pow hδ (hr s), max_eq_right hs.le]
  exact ⟨hBr, heq, hjet.congr_of_eventuallyEq heq⟩

/-- Genuine first parameter/characteristic jets give the actual clipped
material-radius jet on a positive excursion, with the self-center
exclusion DERIVED from the excursion rather than supplied for all labels. -/
theorem hasDerivAt_clipped_physicalRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ}
    {a : ℝ → Parameters ι} {a' : Parameters ι} {γ : ℝ → Plane} {v : Plane} {t δ B : ℝ}
    (hδ : 0 < δ) (ha : HasDerivAt a a' t) (hγ : HasDerivAt γ v t) (hδB : δ ≤ B)
    (hB : B < clippedRoot δ (scalar ε i Ψ (a t, γ t)))
    (hx : ∀ j, j ≠ i → γ t ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, γ t))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) :
    HasDerivAt (fun s => clippedRoot δ (scalar ε i Ψ (a s, γ s)))
      (fderiv ℝ (physicalRadius ε i Ψ) (a t, γ t) (a', v)) t := by
  let r := fun s => physicalRadius ε i Ψ (a s, γ s)
  have hr (s : ℝ) : 0 ≤ r s := PositiveAdaptedMaximum.physicalRadius_nonneg ε i Ψ (a s) (γ s)
  have hB' : B < clippedRoot δ (r t ^ 24) := by
    simpa only [r, PositiveAdaptedMaximum.physicalRadius_pow] using hB
  have hBr := radius_lt_of_barrier_lt hδ (hr t) hδB hB'
  have hcenter : γ t ≠ (a t).2.1 i := by
    intro heq
    have hz : r t = 0 := by
      dsimp only [r, physicalRadius, parameterRadius, radius, inverseFramePoint]
      simp only [CenteredRotatingDensity.norm_coordinates_symm, heq, sub_self, norm_zero, zero_mul]
    rw [hz] at hBr
    linarith
  have hjet := hasDerivAt_physicalRadius ε i ha hγ hcenter hx hb hΨx hΨb
  have hclip := (hasDerivAt_clippedRoot_of_radius_jet hδ hr hδB hB' hjet).2.2
  simpa only [r, PositiveAdaptedMaximum.physicalRadius_pow] using hclip

end EulerLean.Patch.ClippedScalarRadius
