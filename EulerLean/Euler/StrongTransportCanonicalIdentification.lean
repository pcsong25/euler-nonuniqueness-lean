import EulerLean.Euler.CanonicalInitialVelocityTrace
import EulerLean.Euler.TransportConvergence

/-!
# Every-time canonical identification from actual strong transport

Source PDF66-67. Actual uniform strong vorticity convergence gives genuine
strong L1 and finite Lq convergence at EACH closed physical time. The proved
canonical stability theorem then gives local L2 convergence of the actual
canonical velocities. Every finite constructed field is its actual canonical
velocity. Uniqueness of limits of the SAME already chosen local velocity
classes proves their equality, and a countable ball cover gives the whole-plane
AE identity at EVERY closed time, including both endpoints.

No limiting canonical identity, trajectory/flow hypothesis, infinity-norm
uniformity, pointwise field limit, new representative or new subsequence is
supplied. The strong convergence inputs are actual analytic convergence
certificates; the inverse-transport construction discharges them separately.
Spatial null sets may depend on the physical time.
-/

noncomputable section
namespace EulerLean.Compactness
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem UniformStrongLpConvergence.at_time
    {f : ℕ → ℝ → Plane → ℝ} {g : ℝ → Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (h : UniformStrongLpConvergence f g p hp volume) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InitialLpConvergence (fun n => f n t) (g t) p hp := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact ⟨fun n => (h.sequence_path n).memLp t ht, h.limit_path.memLp t ht,
    h.tendstoUniformly.tendsto_at ⟨t, ht⟩⟩

end EulerLean.Compactness
namespace EulerLean.Euler.StrongTransportCanonicalIdentification
open Set Filter MeasureTheory Compactness CanonicalLocalSpatialCompactness CanonicalLocalTimeCompactness
open scoped ENNReal Topology

section Family
variable {w₀ : ℕ → Plane → ℝ}
  (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
  {R : ℝ} (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
  {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
  (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
  {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
  (hconv : ∀ (r : ℝ) (hr : 0 < r), TendstoUniformly
    (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
    (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
  {q : ℝ} (hq : 2 < q) {hq₁ : 1 ≤ ENNReal.ofReal q} {Ω : ℝ → Plane → ℝ}
  (hω1 : UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n)) Ω 1 le_rfl volume)
  (hωq : UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n)) Ω
    (ENNReal.ofReal q) hq₁ volume)

include h1 hTop hs hX hu hconv hq hω1 hωq in
theorem canonical_ae_on_ball {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    u t =ᵐ[volume.restrict (Metric.ball (0 : Plane) r)] canonicalVelocity (Ω t) := by
  let hs1 := hω1.at_time ht
  let hsq := hωq.at_time ht
  have hc := CanonicalInitialVelocityTrace.tendsto_local_classes (r := r) hq
    hs1.sequence_memLp hsq.sequence_memLp hs1.limit_memLp hsq.limit_memLp
    hs1.tendsto_eLpNorm_sub_toReal hsq.tendsto_eLpNorm_sub_toReal
  have heq (n : ℕ) : fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr ⟨t, ht⟩ =
      velocityClass hq r (hs1.sequence_memLp n) (hsq.sequence_memLp n) := by
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun x => BoundedEulerTransport.field_eq_canonicalVelocity
      (h1 n) (hTop n) (hs n) (hX n) t ht x
  have heqc : ((hu r hr).memLp t ht).toLp (u t) = velocityClass hq r hs1.limit_memLp hsq.limit_memLp :=
    tendsto_nhds_unique ((hconv r hr).tendsto_at ⟨t, ht⟩) (by simpa only [← heq] using hc)
  exact (MemLp.toLp_eq_toLp_iff _ _).mp heqc

include h1 hTop hs hX hu hconv hq hω1 hωq in
theorem canonical_ae_every_time :
    ∀ t ∈ Icc (0 : ℝ) 1, u t =ᵐ[volume] canonicalVelocity (Ω t) := by
  intro t ht
  have hlocal (k : ℕ) : ∀ᵐ x ∂volume,
      x ∈ Metric.ball (0 : Plane) ((k : ℝ) + 1) → u t x = canonicalVelocity (Ω t) x :=
    (ae_restrict_iff' measurableSet_ball).mp
      (canonical_ae_on_ball h1 hTop hs hX hu hconv hq hω1 hωq ht (r := (k : ℝ) + 1) (by positivity))
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact hx k (mem_ball_zero_iff.mpr (by linarith))

end Family
end EulerLean.Euler.StrongTransportCanonicalIdentification
