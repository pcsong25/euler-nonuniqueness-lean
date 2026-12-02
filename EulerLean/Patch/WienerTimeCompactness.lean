import EulerLean.Patch.WienerRadiusCompact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Actual compact-time subsequences on a Wiener analytic scale

Source PDF p.86. Input paths have genuine Banach-valued derivatives within
`[0,T]`, a common derivative norm bound, and a common initial norm bound.
The primary mean-value theorem DERIVES their common time Lipschitz bound
and whole-interval norm bound `M + L*T`; neither bound is an assumption.
No continuity of the assigned derivative is required, so this also applies
to genuine C1 paths. The statement includes the degenerate interval T=0.

Actual smaller-radius restriction preserves physical Fourier coefficients
and is a contraction. Its images lie in the compact set proved in
`WienerRadiusCompact`. The genuine common Lipschitz bound supplies
Arzela--Ascoli equicontinuity. This gives one strict subsequence converging
UNIFORMLY in time to a continuous Lipschitz coefficient path, with its norm
bound retained. Physical coefficients also converge uniformly in time;
the limit's actual weighted infinite sum is proved summable and equals
its norm. Input derivative coefficients have genuine weighted summability
and actual scalar derivative jets through the continuous coefficient map.

Uniform convergence and bounded first derivatives do not imply a C1
limit. No derivative of the LIMIT, time-RHS convergence, Galerkin equation,
nonlinear contour estimate or analytic-patch evolution is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.WienerTimeCompactness
open Set Filter Metric WeightedWienerSpace WienerRadiusRestriction WienerRadiusCompact
open scoped Topology NNReal BoundedContinuousFunction
local notation "E" => Space ℤ

abbrev Time (T : ℝ) := ↥(Icc (0 : ℝ) T)

theorem lipschitzOn_of_hasDerivWithinAt {T : ℝ} {g dg : ℝ → E} {L : ℝ≥0}
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (dg t) (Icc (0 : ℝ) T) t)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, ‖dg t‖ ≤ L) :
    LipschitzOnWith L g (Icc (0 : ℝ) T) := by
  exact (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    (fun t ht => by exact_mod_cast hL t ht)

theorem norm_path_le {T M : ℝ} (hT : 0 ≤ T) {g dg : ℝ → E} {L : ℝ≥0}
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (dg t) (Icc (0 : ℝ) T) t)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, ‖dg t‖ ≤ L) (h0 : ‖g 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ‖g t‖ ≤ M + L * T := by
  have hh := (lipschitzOn_of_hasDerivWithinAt hd hL).dist_le_mul t ht 0 ⟨le_rfl, hT⟩
  simp only [dist_eq_norm, sub_zero, Real.norm_of_nonneg ht.1] at hh
  have htri : ‖g t‖ ≤ ‖g t - g 0‖ + ‖g 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g t - g 0) (g 0)
  have hmul := mul_le_mul_of_nonneg_left ht.2 L.2
  calc
    ‖g t‖ ≤ ‖g t - g 0‖ + ‖g 0‖ := htri
    _ ≤ (L : ℝ) * t + M := add_le_add hh h0
    _ ≤ M + L * T := by simpa only [add_comm] using! add_le_add_right hmul M

def path {ρ σ T : ℝ} (h : ρ ≤ σ) (k : ℕ) (g : ℝ → E)
    (hc : ContinuousOn g (Icc (0 : ℝ) T)) : Time T →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t => radiusOperator h k (g t), (radiusOperator h k).continuous.comp hc.domRestrict⟩

theorem path_apply {ρ σ T : ℝ} (h : ρ ≤ σ) (k : ℕ) (g : ℝ → E)
    (hc : ContinuousOn g (Icc (0 : ℝ) T)) (t : Time T) :
    path h k g hc t = radiusOperator h k (g t) := rfl

theorem lipschitz_path {ρ σ T : ℝ} (h : ρ ≤ σ) (k : ℕ) {g dg : ℝ → E} {L : ℝ≥0}
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (dg t) (Icc (0 : ℝ) T) t)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, ‖dg t‖ ≤ L)
    (hc : ContinuousOn g (Icc (0 : ℝ) T)) : LipschitzWith L (path h k g hc) := by
  have hR : LipschitzWith 1 (radiusOperator h k) :=
    (radiusOperator h k).lipschitz.weaken (by exact_mod_cast norm_radiusOperator_le h k)
  simpa only [one_mul, path_apply] using!
    hR.comp (lipschitzOn_of_hasDerivWithinAt hd hL).to_restrict

theorem derivative_weighted_summability (σ : ℝ) (k : ℕ) (dg : ℝ → E) (t : ℝ) :
    Summable (fun m => CircularMultiplier.weight σ k m *
      ‖coefficients (CircularMultiplier.weight σ k) (dg t) m‖) ∧
      (∑' m, CircularMultiplier.weight σ k m *
        ‖coefficients (CircularMultiplier.weight σ k) (dg t) m‖) = ‖dg t‖ :=
  ⟨summable_coefficients (CircularMultiplier.weight_pos σ k) _,
    (norm_eq_weighted_sum (CircularMultiplier.weight_pos σ k) _).symm⟩

theorem hasDerivWithinAt_coefficient {T t : ℝ} {g dg : ℝ → E}
    (σ : ℝ) (k : ℕ) (m : ℤ)
    (hd : HasDerivWithinAt g (dg t) (Icc (0 : ℝ) T) t) :
    HasDerivWithinAt (fun s => coefficients (CircularMultiplier.weight σ k) (g s) m)
      (coefficients (CircularMultiplier.weight σ k) (dg t) m) (Icc (0 : ℝ) T) t := by
  exact ((coefficientCLM (CircularMultiplier.weight σ k) m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd

theorem physical_coefficients_converge {ρ σ T : ℝ} (h : ρ ≤ σ) (k : ℕ)
    {g : ℕ → ℝ → E} {φ : ℕ → ℕ} {z : Time T →ᵇ E}
    (hu : TendstoUniformly (fun n (t : Time T) => radiusOperator h k (g (φ n) t)) z atTop)
    (m : ℤ) :
    TendstoUniformly (fun n (t : Time T) => coefficients (CircularMultiplier.weight σ k) (g (φ n) t) m)
      (fun t => coefficients (CircularMultiplier.weight ρ k) (z t) m) atTop := by
  have hh := (coefficientCLM (CircularMultiplier.weight ρ k) m).uniformContinuous.comp_tendstoUniformly hu
  have heq (n : ℕ) (t : Time T) :
      coefficientCLM (CircularMultiplier.weight ρ k) m (radiusOperator h k (g (φ n) t)) =
        coefficients (CircularMultiplier.weight σ k) (g (φ n) t) m :=
    congrFun (physical_coefficients_radiusOperator h k (g (φ n) t)) m
  simpa only [Function.comp_def, heq, coefficientCLM_apply] using hh

theorem exists_uniformly_convergent_subsequence {ρ σ T M : ℝ} (h : ρ < σ)
    (k : ℕ) (hT : 0 ≤ T) (L : ℝ≥0) (g dg : ℕ → ℝ → E)
    (hd : ∀ n t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (g n) (dg n t) (Icc (0 : ℝ) T) t)
    (hL : ∀ n t, t ∈ Icc (0 : ℝ) T → ‖dg n t‖ ≤ L)
    (h0 : ∀ n, ‖g n 0‖ ≤ M) :
    ∃ z : Time T →ᵇ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ LipschitzWith L z ∧
      (∀ t, ‖z t‖ ≤ M + L * T) ∧
      (∀ t, Summable (fun m => CircularMultiplier.weight ρ k m *
        ‖coefficients (CircularMultiplier.weight ρ k) (z t) m‖) ∧
        (∑' m, CircularMultiplier.weight ρ k m *
          ‖coefficients (CircularMultiplier.weight ρ k) (z t) m‖) = ‖z t‖) ∧
      (∀ m, TendstoUniformly (fun n (t : Time T) =>
        coefficients (CircularMultiplier.weight σ k) (g (φ n) t) m)
        (fun t => coefficients (CircularMultiplier.weight ρ k) (z t) m) atTop) ∧
      TendstoUniformly (fun n (t : Time T) => radiusOperator h.le k (g (φ n) t)) z atTop := by
  have hc (n : ℕ) : ContinuousOn (g n) (Icc (0 : ℝ) T) :=
    (lipschitzOn_of_hasDerivWithinAt (hd n) (hL n)).continuousOn
  let F : ℕ → Time T →ᵇ E := fun n => path h.le k (g n) (hc n)
  let K : Set E := closure ((radiusOperator h.le k) '' closedBall (0 : E) (M + L * T))
  have hK : IsCompact K := isCompact_closure_image_closedBall h k (M + L * T)
  let A : Set (Time T →ᵇ E) := range F
  have hLip (n : ℕ) : LipschitzWith L (F n) := lipschitz_path h.le k (hd n) (hL n) (hc n)
  have hLipA (f : A) : LipschitzWith L (fun t : Time T => f.val t) := by
    obtain ⟨n, hn⟩ := f.property
    simpa only [← hn] using hLip n
  have hEqui : Equicontinuous ((↑) : A → Time T → E) :=
    (LipschitzWith.uniformEquicontinuous _ L hLipA).equicontinuous
  have hRange (f : Time T →ᵇ E) (t : Time T) (hf : f ∈ A) : f t ∈ K := by
    obtain ⟨n, rfl⟩ := hf
    apply subset_closure
    exact ⟨g n t, mem_closedBall_zero_iff.mpr (norm_path_le hT (hd n) (hL n) (h0 n) t.property), rfl⟩
  have hCompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K hK A hRange hEqui
  obtain ⟨z, _, φ, hφ, hz⟩ := hCompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hUniform : TendstoUniformly
      (fun n (t : Time T) => radiusOperator h.le k (g (φ n) t)) z atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hz
  have hPoint (t : Time T) : Tendsto
      (fun n => radiusOperator h.le k (g (φ n) t)) atTop (𝓝 (z t)) := hUniform.tendsto_at t
  refine ⟨z, φ, hφ, ?_, ?_, ?_, ?_, hUniform⟩
  · apply LipschitzWith.of_dist_le_mul
    intro t s
    have hb (n : ℕ) : dist (radiusOperator h.le k (g (φ n) t))
        (radiusOperator h.le k (g (φ n) s)) ≤ L * dist t s := (hLip (φ n)).dist_le_mul t s
    exact le_of_tendsto ((hPoint t).dist (hPoint s)) (Eventually.of_forall hb)
  · intro t
    have hb (n : ℕ) : ‖radiusOperator h.le k (g (φ n) t)‖ ≤ M + L * T := by
      have hR : ‖radiusOperator h.le k (g (φ n) t)‖ ≤ ‖g (φ n) t‖ := by
        simpa only [radiusOperator, WienerRadiusRestriction.operator_apply] using
          norm_restrict_le (CircularMultiplier.weight_pos ρ k) (CircularMultiplier.weight_pos σ k)
            (weight_mono h.le k) (g (φ n) t)
      exact hR.trans (norm_path_le hT (hd (φ n)) (hL (φ n)) (h0 (φ n)) t.property)
    exact le_of_tendsto (hPoint t).norm (Eventually.of_forall hb)
  · intro t
    exact ⟨summable_coefficients (CircularMultiplier.weight_pos ρ k) _,
      (norm_eq_weighted_sum (CircularMultiplier.weight_pos ρ k) _).symm⟩
  · exact physical_coefficients_converge h.le k hUniform

end EulerLean.Patch.WienerTimeCompactness
