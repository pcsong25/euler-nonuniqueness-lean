import EulerLean.Euler.CanonicalLocalSpatialCompactness
import EulerLean.Euler.CanonicalLocalTimeModulus
import EulerLean.Foundation.HalfHolderTimeCompactness

/-!
# Actual local-L2 compactness uniformly in physical time

Source PDF65, Lemma6.3 extraction after (6.7). Every quotient-valued path
is the actual constructed Euler velocity class for planar measure restricted
to the observation ball. The actual pointwise canonical identity identifies
it with the fixed-time compact family. ONE common compact set includes all
sequence indices AND times, from the genuine transported L1/Lq invariants.
The proved actual (6.7) distance bound then gives primary Arzela--Ascoli
uniform-time extraction, with the same explicit modulus for the limit.

The sequence theorem constructs the actual joint Poisson pressures internally;
no pressure, PDE, time derivative, modulus or compactness certificate is an
input. Individual bounded finite-construction data are legitimate inputs,
while their infinity norms enter no common numeric bound. This theorem is for
one positive observation radius; the joint branch/radius diagonal extraction,
actual representative limit and canonical weak Euler passage remain separate.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalLocalTimeCompactness
open Set Filter MeasureTheory BoundedEulerTransport CompactLabelTransport BoundedEulerTimeAverages
open CanonicalLocalSpatialCompactness
open scoped ENNReal Topology BoundedContinuousFunction
abbrev Time := ↥(Icc (0:ℝ) 1)

section OneField
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hs : ∀ a : Plane, a∉Metric.closedBall (0:Plane) R → w₀ a=0)
  {X : ℕ → ℝ → C(Labels R,Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))

def fieldClass (r : ℝ) (hr : 0<r) (t : Time) : Lp Plane 2 (volume.restrict (Metric.ball (0:Plane) r)) :=
  ((strongLocalL2Path_field h1 hTop hs hX r hr).memLp t t.2).toLp (BoundedEulerFlow.field w₀ R X t)

theorem fieldClass_eq_velocityClass {q : ℝ} (hq : 2<q) (r : ℝ) (hr : 0<r) (t : Time) :
    fieldClass h1 hTop hs hX r hr t=velocityClass hq r
      (memLp_vorticity h1 hTop hs hX 1 t t.2)
      (memLp_vorticity h1 hTop hs hX (ENNReal.ofReal q) t t.2) := by
  unfold fieldClass velocityClass
  apply MemLp.toLp_congr
  exact Eventually.of_forall (field_eq_canonicalVelocity h1 hTop hs hX t t.2)

theorem dist_fieldClass_le {q M : ℝ} (hq : 3≤q)
    (hM : (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ (ENNReal.ofReal q) volume).toReal≤M)
    {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
    (r : ℝ) (hr : 0<r) (s t : Time) :
    dist (fieldClass h1 hTop hs hX r hr s) (fieldClass h1 hTop hs hX r hr t)≤
      CanonicalLocalTimeModulus.modulusConstant q M R r*Real.sqrt (dist s t) := by
  unfold fieldClass
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp]
  simpa only [Pi.sub_def,Subtype.dist_eq,Real.dist_eq] using
    (CanonicalLocalTimeModulus.constructed_half_holder h1 hTop hs hX hP hq hM r t.2 s.2).2
end OneField

/-- Actual constructed fields with common L1/Lq and support bounds have ONE
strict subsequence converging uniformly in time in the actual local L2 classes. -/
theorem exists_uniform_local_L2_subsequence {q M R r : ℝ} (hq : 3≤q) (hr : 0<r)
    (w₀ : ℕ → Plane → ℝ) (h1 : ∀ n, MemLp (w₀ n) 1 volume)
    (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n a, a∉Metric.closedBall (0:Plane) R → w₀ n a=0)
    (X : ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal+
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ z : Time →ᵇ Lp Plane 2 (volume.restrict (Metric.ball (0:Plane) r)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ s t, dist (z s) (z t)≤CanonicalLocalTimeModulus.modulusConstant q M R r*Real.sqrt (dist s t)) ∧
        TendstoUniformly (fun n t => fieldClass (h1 (φ n)) (hTop (φ n)) (hs (φ n)) (hX (φ n)) r hr t) z atTop := by
  have hpressure (n : ℕ) : ∃ P : ℝ → Plane → ℝ,
      JointPoissonPressure (BoundedEulerFlow.field (w₀ n) R (X n)) P := by
    obtain ⟨P,hPs,hP2,hPloc,hPt⟩ := JointPressure.exists_joint_pressure_constructed
      (h1 n) (hTop n) (hs n) (hX n)
    exact ⟨P,hPs,hP2,hPloc,hPt⟩
  choose P hP using hpressure
  let ω : (ℕ×Time) → Plane → ℝ := fun i => vorticity (w₀ i.1) R (X i.1) i.2
  have hω1 (i : ℕ×Time) : MemLp (ω i) 1 volume := memLp_vorticity (h1 i.1) (hTop i.1) (hs i.1) (hX i.1) 1 i.2 i.2.2
  have hωq (i : ℕ×Time) : MemLp (ω i) (ENNReal.ofReal q) volume :=
    memLp_vorticity (h1 i.1) (hTop i.1) (hs i.1) (hX i.1) (ENNReal.ofReal q) i.2 i.2.2
  let K := closure (range (fun i : ℕ×Time => velocityClass (by linarith : 2<q) r (hω1 i) (hωq i)))
  have hK : IsCompact K := CanonicalLocalSpatialCompactness.isCompact_closure_range
    (by linarith : 2<q) hr ω hω1 hωq (fun i =>
      BoundedEulerSupport.norm_sum_vorticity_le (h1 i.1) (hTop i.1) (hs i.1) (hX i.1) (hM i.1) i.2 i.2.2)
  let F := fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t
  have hmem (n : ℕ) (t : Time) : F n t∈K := by
    rw [show F n t=velocityClass (by linarith : 2<q) r (hω1 (n,t)) (hωq (n,t)) from
      fieldClass_eq_velocityClass (h1 n) (hTop n) (hs n) (hX n) (by linarith) r hr t]
    exact subset_closure (mem_range_self (n,t))
  obtain ⟨z,φ,hφ,_hz,hmod,hu⟩ := HalfHolderTimeCompactness.exists_uniform_subsequence hK hmem
    (fun n s t => dist_fieldClass_le (h1 n) (hTop n) (hs n) (hX n) hq (hM n) (hP n) r hr s t)
  exact ⟨z,φ,hφ,hmod,hu⟩

end EulerLean.Euler.CanonicalLocalTimeCompactness
