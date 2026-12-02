import EulerLean.Euler.CanonicalWeakVorticityCompactness
import EulerLean.Foundation.WeakL2Support

/-!
# The actual weak spacetime vorticity limit retains the common physical carrier

Source PDF65, support in the weak canonical passage. The ORIGINAL finite
Euler vorticities have a common essential ball from actual MP transport and
common L1/Lq speed bounds. Every actual spacetime L2 representative agrees
with that specified vorticity a.e. BEFORE Fubini. Its strong measurability
makes the joint support predicate measurable, so the genuine section support
assembles to actual product support without an invalid converse to Fubini.

The proved weak-L2 carrier lemma then applies to the actual weak pairings
constructed by CanonicalWeakVorticityCompactness. No support assumption on
the limit, strong convergence, pointwise representative identity or common
vorticity infinity norm is used. This is spacetime-AE support; an EVERY-time
limiting vorticity representative and time-uniform Lq bounds remain open.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakVorticitySupport
open Set Filter MeasureTheory Measure CompactLabelTransport BoundedEulerTransport
open scoped ENNReal Topology

theorem limit_support {q M R : ℝ} (hq : 3≤q)
    (w₀ : ℕ → Plane → ℝ) (h1 : ∀ n, MemLp (w₀ n) 1 volume)
    (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n a, a∉Metric.closedBall (0:Plane) R → w₀ n a=0)
    (X : ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal+
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak : ∀ f : Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n)
        (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    ∀ᵐ z ∂WeakEquation.spacetimeVolume,
      z.2∉Metric.closedBall (0:Plane) (BoundedEulerSupport.supportRadius q M R) → w z=0 := by
  let a (n : ℕ) := SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)
  let S : Set (ℝ×Plane) := Prod.snd ⁻¹' Metric.closedBall (0:Plane) (BoundedEulerSupport.supportRadius q M R)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.preimage measurable_snd
  apply WeakL2Support.ae_zero_outside hS hweak
  intro n
  let F : ℝ×Plane → ℝ := a n
  have hc : F=ᵐ[WeakEquation.spacetimeVolume]
      Function.uncurry (vorticity (w₀ n) R (X n)) := MemLp.coeFn_toLp _
  have hm : MeasurableSet {z | z∉S → F z=0} := by
    have hp := hS.union (measurableSet_eq_fun (g := fun _ : ℝ×Plane => (0:ℝ))
      (Lp.stronglyMeasurable (a n)).measurable measurable_const)
    simp only [imp_iff_not_or,not_not]
    exact hp
  change ∀ᵐ z ∂WeakEquation.spacetimeVolume,z∉S → F z=0
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hc ⊢
  apply (ae_prod_iff_ae_ae hm).mpr
  filter_upwards [ae_ae_of_ae_prod hc,ae_restrict_mem measurableSet_Ioo] with t ht htm
  filter_upwards [ht,BoundedEulerSupport.support_of_initial_lq_bound
    (h1 n) (hTop n) (hs n) (hX n) (by linarith : 2<q) (hM n) t (Ioo_subset_Icc_self htm)] with x he hx
  intro hout
  rw [he]
  exact hx hout

end EulerLean.Euler.CanonicalWeakVorticitySupport
