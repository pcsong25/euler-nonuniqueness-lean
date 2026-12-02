import EulerLean.Euler.CanonicalLocalTimeCompactness
import EulerLean.Foundation.CountableCompactExtraction
import EulerLean.Foundation.HalfHolderPathCompactSet

/-!
# One actual time-compact subsequence for BOTH branches and ALL integer balls

Source PDF65, the common diagonal extraction in (6.6). A countable branch
index includes the two source branches. Each actual local-L2 path lies in a
proved CLOSED COMPACT set of paths, with its radius-dependent (6.7) modulus.
Primary compactness of the countable product gives ONE strict index map
before every branch and every positive integer radius. Convergence is uniform
in physical time for every such coordinate, and each limit retains its modulus.

The actual pressures and every compactness/modulus certificate are constructed
inside the proof from the same finite Euler construction and common initial
L1/Lq/support bounds. There is no common vorticity infinity bound. Different
balls retain their actual different L2 measures. Compatibility on overlapping
balls, a common representative limit and the canonical weak Euler passage are
still separate; no full Lemma6.3 or Proposition6.1 completion is asserted.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalJointTimeCompactness
open Set Filter MeasureTheory BoundedEulerTransport CompactLabelTransport BoundedEulerTimeAverages
open CanonicalLocalSpatialCompactness CanonicalLocalTimeCompactness
open scoped ENNReal Topology BoundedContinuousFunction

theorem exists_common_subsequence {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a∉Metric.closedBall (0:Plane) R → w₀ b n a=0)
    (X : B → ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ z : ∀ (b : B) (k : ℕ), Time →ᵇ Lp Plane 2
        (volume.restrict (Metric.ball (0:Plane) ((k:ℝ)+1))),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (b : B) (k : ℕ),
        (∀ s t, dist (z b k s) (z b k t)≤
          CanonicalLocalTimeModulus.modulusConstant q M R ((k:ℝ)+1)*Real.sqrt (dist s t)) ∧
        TendstoUniformly (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n))
          (hX b (φ n)) ((k:ℝ)+1) (by positivity) t) (z b k) atTop := by
  have hpressure (b : B) (n : ℕ) : ∃ P : ℝ → Plane → ℝ,
      JointPoissonPressure (BoundedEulerFlow.field (w₀ b n) R (X b n)) P := by
    obtain ⟨P,hPs,hP2,hPloc,hPt⟩ := JointPressure.exists_joint_pressure_constructed
      (h1 b n) (hTop b n) (hs b n) (hX b n)
    exact ⟨P,hPs,hP2,hPloc,hPt⟩
  choose P hP using hpressure
  let r : B×ℕ → ℝ := fun i => (i.2:ℝ)+1
  have hr (i : B×ℕ) : 0<r i := by dsimp [r];positivity
  let ω : (B×ℕ) → (ℕ×Time) → Plane → ℝ := fun i j => vorticity (w₀ i.1 j.1) R (X i.1 j.1) j.2
  have hω1 (i : B×ℕ) (j : ℕ×Time) : MemLp (ω i j) 1 volume :=
    memLp_vorticity (h1 i.1 j.1) (hTop i.1 j.1) (hs i.1 j.1) (hX i.1 j.1) 1 j.2 j.2.2
  have hωq (i : B×ℕ) (j : ℕ×Time) : MemLp (ω i j) (ENNReal.ofReal q) volume :=
    memLp_vorticity (h1 i.1 j.1) (hTop i.1 j.1) (hs i.1 j.1) (hX i.1 j.1) (ENNReal.ofReal q) j.2 j.2.2
  let K (i : B×ℕ) := closure (range (fun j : ℕ×Time => velocityClass (by linarith : 2<q) (r i) (hω1 i j) (hωq i j)))
  have hK (i : B×ℕ) : IsCompact (K i) :=
    CanonicalLocalSpatialCompactness.isCompact_closure_range (by linarith : 2<q) (hr i) (ω i) (hω1 i) (hωq i)
      (fun j => BoundedEulerSupport.norm_sum_vorticity_le
        (h1 i.1 j.1) (hTop i.1 j.1) (hs i.1 j.1) (hX i.1 j.1) (hM i.1 j.1) j.2 j.2.2)
  let C : B×ℕ → ℝ := fun i => CanonicalLocalTimeModulus.modulusConstant q M R (r i)
  let A (i : B×ℕ) := HalfHolderPathCompactSet.family (T:=Time) (K i) (C i)
  have hA (i : B×ℕ) : IsCompact (A i) := HalfHolderPathCompactSet.isCompact_family (hK i) (C i)
  have hcont (n : ℕ) (i : B×ℕ) : Continuous (fieldClass (h1 i.1 n) (hTop i.1 n) (hs i.1 n) (hX i.1 n) (r i) (hr i)) :=
    (strongLocalL2Path_field (h1 i.1 n) (hTop i.1 n) (hs i.1 n) (hX i.1 n) (r i) (hr i)).continuous
  let F (n : ℕ) (i : B×ℕ) : Time →ᵇ Lp Plane 2 (volume.restrict (Metric.ball (0:Plane) (r i))) :=
    HalfHolderTimeCompactness.path (hcont n i)
  have hmem (n : ℕ) (i : B×ℕ) : F n i∈A i := by
    constructor
    · intro t
      change fieldClass (h1 i.1 n) (hTop i.1 n) (hs i.1 n) (hX i.1 n) (r i) (hr i) t∈K i
      rw [fieldClass_eq_velocityClass (h1 i.1 n) (hTop i.1 n) (hs i.1 n) (hX i.1 n)
        (by linarith : 2<q) (r i) (hr i) t]
      exact subset_closure (mem_range_self (n,t))
    · intro s t
      exact dist_fieldClass_le (h1 i.1 n) (hTop i.1 n) (hs i.1 n) (hX i.1 n)
        hq (hM i.1 n) (hP i.1 n) (r i) (hr i) s t
  obtain ⟨z,φ,hφ,hz,hu⟩ := CountableCompactExtraction.exists_common_subsequence hA F hmem
  refine ⟨fun b k => z (b,k),φ,hφ,?_⟩
  intro b k
  refine ⟨(hz (b,k)).2,?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hu (b,k))

end EulerLean.Euler.CanonicalJointTimeCompactness
