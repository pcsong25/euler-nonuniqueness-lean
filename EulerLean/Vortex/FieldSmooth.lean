import EulerLean.Vortex.PointVortex
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Smoothness of the actual isolated vortex vector field

The field is the pair of velocities derived from the exact normalized kernel
in Section 2.1, equation (2.1), PDF page 11. The collision-free domain excludes
both same-sign collisions and cross collisions. All smoothness is over the
real scalar field, with the explicit C∞ order `(⊤ : ℕ∞)`.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace EulerLean.Vortex

/-- The state space of the two labeled vectors in the centrally symmetric system. -/
abbrev VortexState := Plane × Plane

/-- All four labeled vortices z,−z,w,−w are distinct on this domain. -/
def collisionFree : Set VortexState :=
  {x | x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 - x.2 ≠ 0 ∧ x.1 + x.2 ≠ 0}

/-- The actual isolated field from the kernel-derived equations (2.1). -/
def isolatedField (x : VortexState) : VortexState :=
  (positiveVelocity x.1 x.2, negativeVelocity x.1 x.2)

theorem collisionFree_isOpen : IsOpen collisionFree := by
  exact (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      ((isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const).inter
        (isOpen_ne_fun (continuous_fst.add continuous_snd) continuous_const)))

/-- The physical kernel is real smooth away from its singularity. -/
theorem kernel_contDiffAt {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) kernel z := by
  have hstar : ContDiff ℝ (⊤ : ℕ∞) (star : Plane → Plane) := Complex.conjCLE.contDiff
  have hinv := hstar.contDiffAt.inv (star_ne_zero.mpr hz)
  have hk : kernel = fun y : Plane => Complex.I * (star y)⁻¹ := by
    funext y
    rw [kernel_eq_I_div_conj, div_eq_mul_inv]
  rw [hk]
  exact contDiffAt_const.mul hinv

theorem positiveVelocity_contDiffAt {x : VortexState} (hx : x ∈ collisionFree) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : VortexState => positiveVelocity y.1 y.2) x := by
  have hself := (kernel_contDiffAt (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hx.1)).comp x
    (contDiffAt_const.mul contDiffAt_fst)
  have hminus := (kernel_contDiffAt hx.2.2.1).comp x (contDiffAt_fst.sub contDiffAt_snd)
  have hplus := (kernel_contDiffAt hx.2.2.2).comp x (contDiffAt_fst.add contDiffAt_snd)
  simpa only [positiveVelocity, Function.comp_def] using (hself.sub hminus).sub hplus

theorem negativeVelocity_contDiffAt {x : VortexState} (hx : x ∈ collisionFree) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : VortexState => negativeVelocity y.1 y.2) x := by
  have hm : x.2 - x.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx.2.2.1))
  have hp : x.2 + x.1 ≠ 0 := by simpa only [add_comm] using hx.2.2.2
  have hself := (kernel_contDiffAt (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hx.2.1)).comp x
    (contDiffAt_const.mul contDiffAt_snd)
  have hminus := (kernel_contDiffAt hm).comp x (contDiffAt_snd.sub contDiffAt_fst)
  have hplus := (kernel_contDiffAt hp).comp x (contDiffAt_snd.add contDiffAt_fst)
  simpa only [negativeVelocity, Function.comp_def] using (hself.neg.add hminus).add hplus

theorem isolatedField_contDiffAt {x : VortexState} (hx : x ∈ collisionFree) :
    ContDiffAt ℝ (⊤ : ℕ∞) isolatedField x :=
  (positiveVelocity_contDiffAt hx).prodMk (negativeVelocity_contDiffAt hx)

theorem isolatedField_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) isolatedField collisionFree :=
  fun _ hx => (isolatedField_contDiffAt hx).contDiffWithinAt

theorem isolatedField_continuousOn : ContinuousOn isolatedField collisionFree :=
  isolatedField_contDiffOn.continuousOn

theorem isolatedField_continuousOn_fderiv :
    ContinuousOn (fderiv ℝ isolatedField) collisionFree :=
  isolatedField_contDiffOn.continuousOn_fderiv_of_isOpen collisionFree_isOpen (by simp)

/-- A neighborhood contained in the collision-free domain with a genuine Lipschitz bound. -/
theorem isolatedField_exists_lipschitzOnWith {x : VortexState} (hx : x ∈ collisionFree) :
    ∃ K : ℝ≥0, ∃ s : Set VortexState,
      s ∈ 𝓝 x ∧ s ⊆ collisionFree ∧ LipschitzOnWith K isolatedField s := by
  have hC1 : ContDiffAt ℝ 1 isolatedField x := (isolatedField_contDiffAt hx).of_le (by simp)
  obtain ⟨K, s, hs, hLip⟩ := hC1.exists_lipschitzOnWith
  exact ⟨K, s ∩ collisionFree, inter_mem hs (collisionFree_isOpen.mem_nhds hx),
    Set.inter_subset_right, hLip.mono Set.inter_subset_left⟩

/-- A genuine local solution of (2.1), remaining collision-free on its interval. -/
theorem isolatedField_exists_local_solution {x : VortexState} (hx : x ∈ collisionFree) (t₀ : ℝ) :
    ∃ γ : ℝ → VortexState, γ t₀ = x ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        γ t ∈ collisionFree ∧ HasDerivAt γ (isolatedField (γ t)) t := by
  have hC1 : ContDiffAt ℝ 1 isolatedField x := (isolatedField_contDiffAt hx).of_le (by simp)
  obtain ⟨γ, hγ, ε, hε, hode⟩ :=
    hC1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
  have hcontinuous := (hode t₀ ht₀).continuousAt
  have hpreimage : {t : ℝ | γ t ∈ collisionFree} ∈ 𝓝 t₀ :=
    hcontinuous (collisionFree_isOpen.mem_nhds (by rw [hγ]; exact hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpreimage
  refine ⟨γ, hγ, min ε δ, lt_min hε hδ, ?_⟩
  intro t ht
  have htε : t ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := by
    have := min_le_left ε δ
    constructor <;> linarith [ht.1, ht.2]
  have htdist : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_right ε δ
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨hball htdist, hode t htε⟩

/-- Local uniqueness for actual integral curves through a collision-free initial state. -/
theorem isolatedField_local_unique {x : VortexState} (hx : x ∈ collisionFree)
    {t₀ : ℝ} {f g : ℝ → VortexState} (hfx : f t₀ = x) (hgx : g t₀ = x)
    (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (isolatedField (f t)) t)
    (hg : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (isolatedField (g t)) t) : f =ᶠ[𝓝 t₀] g := by
  obtain ⟨K, s, hs, hsub, hLip⟩ := isolatedField_exists_lipschitzOnWith hx
  have hf₀ : HasDerivAt f (isolatedField (f t₀)) t₀ := hf.self_of_nhds
  have hg₀ : HasDerivAt g (isolatedField (g t₀)) t₀ := hg.self_of_nhds
  have hfs : ∀ᶠ t in 𝓝 t₀, f t ∈ s := hf₀.continuousAt (by rw [hfx]; exact hs)
  have hgs : ∀ᶠ t in 𝓝 t₀, g t ∈ s := hg₀.continuousAt (by rw [hgx]; exact hs)
  exact ODE_solution_unique_of_eventually (v := fun _ => isolatedField) (s := fun _ => s)
    (Eventually.of_forall fun _ => hLip) (hf.and hfs) (hg.and hgs) (hfx.trans hgx.symm)

end EulerLean.Vortex
