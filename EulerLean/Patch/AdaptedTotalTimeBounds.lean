import EulerLean.Patch.AdaptedInteractionTimeBounds
import EulerLean.Patch.AdaptedExteriorTimeBounds

/-!
# The actual point/exterior decomposition of the source correction

The source regular stream is the genuine finite logarithmic point sum plus
the actual exterior stream. Centering commutes with this sum only after
the actual derivatives at the center have been justified. The resulting
identity retains the entire rotation term inside the fixed circulation.
Temporal bounds use the same interaction and exterior functions, with
genuine moving-center derivatives and a fixed circulation.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedTotalTimeBounds

open Set Filter AdaptedRadius AdaptedTimeDerivative AdaptedInteractionTimeBounds
open scoped Topology

theorem centeredStream_sum_add {ι : Type*} (s : Finset ι) {f : ι → Plane → ℝ}
    {P : Plane → ℝ} {b : Plane} (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) b)
    (hP : DifferentiableAt ℝ P b) (y : Plane) :
    centeredStream (fun x => (∑ j ∈ s, f j x) + P x) b y =
      (∑ j ∈ s, centeredStream (f j) b y) + centeredStream P b y := by
  have hd := fderiv_fun_add (DifferentiableAt.fun_sum hf) hP
  unfold centeredStream
  rw [hd, fderiv_fun_sum hf]
  simp only [add_apply, sum_apply, Finset.sum_sub_distrib]
  ring

theorem centeredStream_const_mul {P : Plane → ℝ} {b : Plane}
    (hP : DifferentiableAt ℝ P b) (c : ℝ) (y : Plane) :
    centeredStream (fun x => c * P x) b y = c * centeredStream P b y := by
  unfold centeredStream
  rw [(hP.hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Exact decomposition of the unchanged source correction, rather than
defining the difficult correction to be a desired temporal rate. -/
theorem correction_regularPointStream_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → Plane) (i : ι) {P : Plane → ℝ}
    (hsep : ∀ j, j ≠ i → b i ≠ b j) (hP : DifferentiableAt ℝ P (b i))
    (θ Ω : ℝ) (y : Plane) :
    correction (regularPointStream ε b i P) (b i) θ (ε i) Ω y =
      (∑ j ∈ Finset.univ.erase i, (ε j / ε i) *
        centeredStream (fun x => G0 (x - b j)) (b i) (rotation (Circle.exp θ) y)) +
      correction P (b i) θ (ε i) Ω y := by
  have hf (j : ι) (hj : j ∈ Finset.univ.erase i) :
      DifferentiableAt ℝ (fun x : Plane => G0 (x - b j)) (b i) :=
    ((contDiffAt_G0 (sub_ne_zero.mpr (hsep j (Finset.mem_erase.mp hj).1))).comp
      (b i) (f := fun x : Plane => x - b j) (contDiffAt_id.sub contDiffAt_const)).differentiableAt (by simp)
  have hfc (j : ι) (hj : j ∈ Finset.univ.erase i) := (hf j hj).const_mul (ε j)
  have hs := centeredStream_sum_add (Finset.univ.erase i) hfc hP (rotation (Circle.exp θ) y)
  have hsum : (∑ j ∈ Finset.univ.erase i,
      centeredStream (fun x => ε j * G0 (x - b j)) (b i) (rotation (Circle.exp θ) y)) =
      ∑ j ∈ Finset.univ.erase i,
        ε j * centeredStream (fun x => G0 (x - b j)) (b i) (rotation (Circle.exp θ) y) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact centeredStream_const_mul (hf j hj) (ε j) _
  have hdiv : (∑ j ∈ Finset.univ.erase i, (ε j / ε i) *
      centeredStream (fun x => G0 (x - b j)) (b i) (rotation (Circle.exp θ) y)) =
      (∑ j ∈ Finset.univ.erase i, ε j *
        centeredStream (fun x => G0 (x - b j)) (b i) (rotation (Circle.exp θ) y)) / ε i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold correction rotatedStream regularPointStream
  rw [hs, hsum, hdiv]
  ring

/-- The unchanged source correction, with the actual time-dependent
regular point sum and exterior stream. -/
def totalCorrection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ)
    (P : SpaceTime → ℝ) (i : ι) (s : ℝ) (y : Plane) : ℝ :=
  correction (regularPointStream ε (fun j => b j s) i (fun x => P (s, x)))
    (b i s) (θ s) (ε i) (Ω s) y

/-- Actual point and exterior differentiation combine for the literal
source correction. Only the exterior's actual spatial/material Hessians
enter this calculus statement; velocity applications derive those bounds
separately. No desired q-time derivative or K0 bound is supplied. -/
theorem actual_total_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℝ} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} {P : SpaceTime → ℝ}
    {t Ω' ell r W₀ D₀ A B : ℝ} {c c' : Plane} {W δ : ι → Plane} {y : Plane} (i : ι)
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 2) (hW₀ : 0 ≤ W₀) (hD₀ : 0 ≤ D₀)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hb : ∀ j, HasDerivAt (b j) (c' + Ω t • perp (b j t - c) + W j + δ j) t)
    (hε : ∀ j, |ε j| = 1) (hsep : ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    (hW : ∀ j, ‖W j‖ ≤ W₀) (hδ : ∀ j, ‖δ j‖ ≤ D₀)
    (hPb : ContDiffAt ℝ 2 P (t, b i t))
    (hPx : DifferentiableAt ℝ P (t, b i t + rotation (Circle.exp (θ t)) y))
    (hP : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ContDiffAt ℝ 2 (fun z => P (t, z)) x)
    (hPH : ∀ x : Plane, ‖x - b i t‖ < 2 * r → ‖AdaptedDerivativeBounds.secondDerivative (fun z => P (t, z)) x‖ ≤ A)
    (hM : ∀ x : Plane, ‖x - b i t‖ < 2 * r →
      ContDiffAt ℝ 2 (materialScalar P t (c' + Ω t • perp (b i t - c) + W i + δ i)) x)
    (hMH : ∀ x : Plane, ‖x - b i t‖ < 2 * r →
      ‖AdaptedDerivativeBounds.secondDerivative
        (materialScalar P t (c' + Ω t • perp (b i t - c) + W i + δ i)) x‖ ≤ B)
    (hy : ‖y‖ < r) :
    HasDerivAt (fun s => totalCorrection ε b θ Ω P i s y)
      (clusterRate ε b θ i t W δ y +
        correctionRate P (b i t) (θ t) (ε i) Ω' (Ω t) t
          (c' + Ω t • perp (b i t - c) + W i + δ i) y) t ∧
      |clusterRate ε b θ i t W δ y +
        correctionRate P (b i t) (θ t) (ε i) Ω' (Ω t) t
          (c' + Ω t • perp (b i t - c) + W i + δ i) y| ≤
        ((4 * Fintype.card ι / ell ^ 3) * (W₀ + D₀) + B + |Ω t| * A + |Ω'| / 2) * ‖y‖ ^ 2 := by
  have hp := actual_cluster_time_bound hell hW₀ hD₀ i hθ hb hε hsep hW hδ (hy.le.trans hrl)
  have he := hasDerivAt_timeCorrection_source_angle (ε := ε i) (hb i) hθ hΩ hPb hPx
  have hsepEvent : ∀ᶠ s in 𝓝 t, ∀ j, j ≠ i → b i s ≠ b j s := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hji => (hji hj).elim
    · have hne : b i t - b j t ≠ 0 := norm_pos_iff.mp (hell.trans_le (hsep j hj))
      have hc := (hb i).continuousAt.sub (hb j).continuousAt
      filter_upwards [hc.eventually (eventually_ne_nhds hne)] with s hs
      exact fun _ => sub_ne_zero.mp hs
  have hreg : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ P (s, b i s) :=
    (continuousAt_id.prodMk (hb i).continuousAt).eventually
      ((hPb.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by norm_num))
  have heq : (fun s => totalCorrection ε b θ Ω P i s y) =ᶠ[𝓝 t]
      fun s => interactionCorrection ε b θ i s y + timeCorrection P (b i) θ Ω (ε i) s y := by
    filter_upwards [hsepEvent, hreg] with s hss hps
    exact correction_regularPointStream_eq ε (fun j => b j s) i hss
      (hps.comp (b i s) (((hasFDerivAt_const (𝕜 := ℝ) s (b i s)).prodMk
        (hasFDerivAt_id (b i s))).differentiableAt)) (θ s) (Ω s) y
  refine ⟨(hp.1.add he).congr_of_eventuallyEq heq, ?_⟩
  have hex := AdaptedExteriorTimeBounds.correctionRate_bound
    (θ := θ t) (Ω' := Ω') (θ' := Ω t) hr (hε i) hP hPH hM hMH hy
  exact (abs_add_le _ _).trans ((add_le_add hp.2 hex).trans_eq (by ring))

end EulerLean.Patch.AdaptedTotalTimeBounds
