import EulerLean.Vortex.FieldSmooth
import EulerLean.Vortex.CenteredGeometry

/-!
# The general labeled four-vortex field

Source: Section 2.1 and the nearby states in Proposition 2.2, PDF pp. 11, 15–16.
The circulations are `(+1,+1,-1,-1)` and the kernel has no `1/(2π)` factor.
The field lives on the full configuration space; its unweighted centroid is
not assumed to be constant or to define an invariant subspace.
-/

noncomputable section

namespace EulerLean.Vortex.ConfigurationField

open Set Filter
open scoped Topology NNReal

abbrev Configuration := Fin 4 → Plane

/-- The four labeled unit circulations, with the two positive labels first. -/
def strength : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The genuine all-pair-distinct domain of the general four-vortex system. -/
def collisionFree : Set Configuration :=
  {y | ∀ i j : Fin 4, i ≠ j → y i ≠ y j}

/-- The actual velocity sum over the other three labels, excluding self interaction. -/
def field (y : Configuration) (i : Fin 4) : Plane :=
  ∑ j : Fin 4, if j = i then 0 else strength j • kernel (y i - y j)

theorem field_eq_sum_erase (y : Configuration) (i : Fin 4) :
    field y i = ∑ j ∈ (Finset.univ.erase i), strength j • kernel (y i - y j) := by
  classical
  rw [field, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_true, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [if_neg (Finset.mem_erase.mp hj).1]

theorem collisionFree_isOpen : IsOpen collisionFree := by
  unfold collisionFree
  simp_rw [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using
      (isOpen_ne_fun (show Continuous (fun y : Configuration => y i) from continuous_apply i)
        (show Continuous (fun y : Configuration => y j) from continuous_apply j))

/-- Every row is real C∞ on the genuine noncollision domain. -/
theorem field_contDiffAt {y : Configuration} (hy : y ∈ collisionFree) :
    ContDiffAt ℝ (⊤ : ℕ∞) field y := by
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _hj
  by_cases hji : j = i
  · simp only [if_pos hji]
    exact contDiffAt_const
  · simp only [if_neg hji]
    exact (contDiffAt_const (c := strength j)).smul ((kernel_contDiffAt
      (sub_ne_zero.mpr (hy i j (Ne.symm hji)))).comp y
        ((contDiffAt_apply ℝ Plane i y).sub (contDiffAt_apply ℝ Plane j y)))

theorem field_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) field collisionFree :=
  fun _ hy => (field_contDiffAt hy).contDiffWithinAt

theorem field_exists_lipschitzOnWith {y : Configuration} (hy : y ∈ collisionFree) :
    ∃ K : ℝ≥0, ∃ s : Set Configuration,
      s ∈ 𝓝 y ∧ s ⊆ collisionFree ∧ LipschitzOnWith K field s := by
  have hC1 : ContDiffAt ℝ 1 field y := (field_contDiffAt hy).of_le (by simp)
  obtain ⟨K, s, hs, hLip⟩ := hC1.exists_lipschitzOnWith
  exact ⟨K, s ∩ collisionFree, inter_mem hs (collisionFree_isOpen.mem_nhds hy),
    Set.inter_subset_right, hLip.mono Set.inter_subset_left⟩

/-- A genuine local integral curve through every noncolliding general configuration. -/
theorem field_exists_local_solution {y : Configuration} (hy : y ∈ collisionFree) (t₀ : ℝ) :
    ∃ γ : ℝ → Configuration, γ t₀ = y ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        γ t ∈ collisionFree ∧ HasDerivAt γ (field (γ t)) t := by
  have hC1 : ContDiffAt ℝ 1 field y := (field_contDiffAt hy).of_le (by simp)
  obtain ⟨γ, hγ, ε, hε, hode⟩ :=
    hC1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
  have hpreimage : {t : ℝ | γ t ∈ collisionFree} ∈ 𝓝 t₀ :=
    (hode t₀ ht₀).continuousAt (collisionFree_isOpen.mem_nhds (by rw [hγ]; exact hy))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpreimage
  refine ⟨γ, hγ, min ε δ, lt_min hε hδ, ?_⟩
  intro t ht
  have htε : t ∈ Ioo (t₀ - ε) (t₀ + ε) := by
    have := min_le_left ε δ
    constructor <;> linarith [ht.1, ht.2]
  have htdist : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_right ε δ
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨hball htdist, hode t htε⟩

/-- Local uniqueness for actual solutions of the full four-label field. -/
theorem field_local_unique {y : Configuration} (hy : y ∈ collisionFree)
    {t₀ : ℝ} {f g : ℝ → Configuration} (hfy : f t₀ = y) (hgy : g t₀ = y)
    (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (field (f t)) t)
    (hg : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (field (g t)) t) : f =ᶠ[𝓝 t₀] g := by
  obtain ⟨K, s, hs, _hsub, hLip⟩ := field_exists_lipschitzOnWith hy
  have hf₀ := hf.self_of_nhds
  have hg₀ := hg.self_of_nhds
  have hfs : ∀ᶠ t in 𝓝 t₀, f t ∈ s := hf₀.continuousAt (by rw [hfy]; exact hs)
  have hgs : ∀ᶠ t in 𝓝 t₀, g t ∈ s := hg₀.continuousAt (by rw [hgy]; exact hs)
  exact ODE_solution_unique_of_eventually (v := fun _ => field) (s := fun _ => s)
    (Eventually.of_forall fun _ => hLip) (hf.and hfs) (hg.and hgs) (hfy.trans hgy.symm)

/-- The actual first positive-label equation. -/
theorem field_zero (y : Configuration) :
    field y 0 = kernel (y 0 - y 1) - kernel (y 0 - y 2) - kernel (y 0 - y 3) := by
  simp [field, strength, Fin.sum_univ_succ]
  abel

theorem field_one (y : Configuration) :
    field y 1 = kernel (y 1 - y 0) - kernel (y 1 - y 2) - kernel (y 1 - y 3) := by
  simp [field, strength, Fin.sum_univ_succ]
  abel

theorem field_two (y : Configuration) :
    field y 2 = kernel (y 2 - y 0) + kernel (y 2 - y 1) - kernel (y 2 - y 3) := by
  simp [field, strength, Fin.sum_univ_succ]
  abel

theorem field_three (y : Configuration) :
    field y 3 = kernel (y 3 - y 0) + kernel (y 3 - y 1) - kernel (y 3 - y 2) := by
  simp [field, strength, Fin.sum_univ_succ]
  abel

/-- The same central labeling used by the source's isolated two-axis system. -/
def centralState (z w : Plane) : Configuration := CenteredGeometry.points 0 z w

@[simp] theorem centralState_zero (z w : Plane) : centralState z w 0 = z := by
  simp [centralState, CenteredGeometry.points]

@[simp] theorem centralState_one (z w : Plane) : centralState z w 1 = -z := by
  simp [centralState, CenteredGeometry.points]

@[simp] theorem centralState_two (z w : Plane) : centralState z w 2 = w := by
  simp [centralState, CenteredGeometry.points]

@[simp] theorem centralState_three (z w : Plane) : centralState z w 3 = -w := by
  simp [centralState, CenteredGeometry.points]

theorem field_central_zero (z w : Plane) :
    field (centralState z w) 0 = positiveVelocity z w := by
  rw [field_zero, centralState_zero, centralState_one, centralState_two, centralState_three]
  rw [show z - -z = 2 * z by ring, sub_neg_eq_add]
  rfl

theorem field_central_one (z w : Plane) :
    field (centralState z w) 1 = -positiveVelocity z w := by
  rw [field_one, centralState_zero, centralState_one, centralState_two, centralState_three]
  rw [show -z - z = -(2 * z) by ring, show -z - w = -(z + w) by ring,
    show -z - -w = -(z - w) by ring]
  simp only [kernel_neg, positiveVelocity]
  abel

theorem field_central_two (z w : Plane) :
    field (centralState z w) 2 = negativeVelocity z w := by
  rw [field_two, centralState_zero, centralState_one, centralState_two, centralState_three]
  rw [show w - -w = 2 * w by ring, sub_neg_eq_add]
  unfold negativeVelocity
  abel

theorem field_central_three (z w : Plane) :
    field (centralState z w) 3 = -negativeVelocity z w := by
  rw [field_three, centralState_zero, centralState_one, centralState_two, centralState_three]
  rw [show -w - z = -(w + z) by ring, show -w - -z = -(w - z) by ring,
    show -w - w = -(2 * w) by ring]
  simp only [kernel_neg, negativeVelocity]
  abel

/-- Exact restriction of the full field to the actual symmetric labeled states. -/
theorem field_central (z w : Plane) :
    field (centralState z w) = centralState (positiveVelocity z w) (negativeVelocity z w) := by
  funext i
  fin_cases i
  · change field (centralState z w) (0 : Fin 4) = centralState _ _ (0 : Fin 4)
    rw [centralState_zero]
    exact field_central_zero z w
  · change field (centralState z w) (1 : Fin 4) = centralState _ _ (1 : Fin 4)
    rw [centralState_one]
    exact field_central_one z w
  · change field (centralState z w) (2 : Fin 4) = centralState _ _ (2 : Fin 4)
    rw [centralState_two]
    exact field_central_two z w
  · change field (centralState z w) (3 : Fin 4) = centralState _ _ (3 : Fin 4)
    rw [centralState_three]
    exact field_central_three z w

theorem centralState_mem_collisionFree_iff (z w : Plane) :
    centralState z w ∈ collisionFree ↔ (z, w) ∈ Vortex.collisionFree := by
  constructor
  · intro hy
    have h01 := hy 0 1 (by decide)
    have h23 := hy 2 3 (by decide)
    have h02 := hy 0 2 (by decide)
    have h03 := hy 0 3 (by decide)
    simp only [centralState_zero, centralState_one, centralState_two, centralState_three] at *
    refine ⟨?_, ?_, sub_ne_zero.mpr h02, ?_⟩
    · change z ≠ 0
      intro hz
      exact h01 (by simp [hz])
    · change w ≠ 0
      intro hw
      exact h23 (by simp [hw])
    · simpa only [sub_neg_eq_add] using sub_ne_zero.mpr h03
  · intro hx
    have h01 : z ≠ -z := by
      apply sub_ne_zero.mp
      have h : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hx.1
      convert h using 1
      ring
    have h23 : w ≠ -w := by
      apply sub_ne_zero.mp
      have h : (2 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hx.2.1
      convert h using 1
      ring
    have h02 : z ≠ w := sub_ne_zero.mp hx.2.2.1
    have h03 : z ≠ -w := sub_ne_zero.mp (by simpa only [sub_neg_eq_add] using hx.2.2.2)
    have h12 : -z ≠ w := by
      intro h
      apply hx.2.2.2
      rw [← h]
      ring
    have h13 : -z ≠ -w := fun h => h02 (neg_injective h)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [centralState, CenteredGeometry.points, ne_comm]

/-- Every actual symmetric two-axis trajectory is a trajectory of the general field. -/
theorem hasDerivAt_centralState {z w : ℝ → Plane} {t : ℝ}
    (hz : HasDerivAt z (positiveVelocity (z t) (w t)) t)
    (hw : HasDerivAt w (negativeVelocity (z t) (w t)) t) :
    HasDerivAt (fun s => centralState (z s) (w s)) (field (centralState (z t) (w t))) t := by
  rw [field_central]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [centralState, CenteredGeometry.points] using hz
  · simpa [centralState, CenteredGeometry.points, Pi.neg_def] using hz.neg
  · simpa [centralState, CenteredGeometry.points] using hw
  · simpa [centralState, CenteredGeometry.points, Pi.neg_def] using hw.neg

/-- The physically conserved signed impulse; it is not the unweighted centroid. -/
def signedImpulse (y : Configuration) : Plane := ∑ i : Fin 4, strength i • y i

theorem signedImpulse_eq (y : Configuration) :
    signedImpulse y = y 0 + y 1 - y 2 - y 3 := by
  simp [signedImpulse, strength, Fin.sum_univ_succ]
  abel

theorem kernel_sub_reverse (z w : Plane) : kernel (w - z) = -kernel (z - w) := by
  rw [show w - z = -(z - w) by ring, kernel_neg]

/-- Pairwise antisymmetry cancels the signed impulse of the actual full field. -/
theorem signedImpulse_field (y : Configuration) : signedImpulse (field y) = 0 := by
  rw [signedImpulse_eq, field_zero, field_one, field_two, field_three,
    kernel_sub_reverse (y 0) (y 1), kernel_sub_reverse (y 0) (y 2),
    kernel_sub_reverse (y 0) (y 3), kernel_sub_reverse (y 1) (y 2),
    kernel_sub_reverse (y 1) (y 3), kernel_sub_reverse (y 2) (y 3)]
  abel

theorem hasDerivAt_signedImpulse {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => signedImpulse (y s)) 0 t := by
  have h := (((hasDerivAt_pi.mp hy 0).add (hasDerivAt_pi.mp hy 1)).sub
    (hasDerivAt_pi.mp hy 2)).sub (hasDerivAt_pi.mp hy 3)
  have hr : field (y t) 0 + field (y t) 1 - field (y t) 2 - field (y t) 3 = 0 :=
    (signedImpulse_eq (field (y t))).symm.trans (signedImpulse_field (y t))
  simpa only [signedImpulse_eq, hr, Pi.add_def, Pi.sub_def] using h

/-- The signed impulse is constant along every actual trajectory on an open interval. -/
theorem signedImpulse_eq_initial {y : ℝ → Configuration} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hy : ∀ t ∈ s, HasDerivAt y (field (y t)) t) :
    ∀ t ∈ s, signedImpulse (y t) = signedImpulse (y t₀) := by
  intro t ht
  exact hs.is_const_of_deriv_eq_zero hsc
    (fun v hv => (hasDerivAt_signedImpulse (hy v hv)).differentiableAt.differentiableWithinAt)
    (fun v hv => (hasDerivAt_signedImpulse (hy v hv)).deriv) ht ht₀

end EulerLean.Vortex.ConfigurationField
