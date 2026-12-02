import EulerLean.Euler.CanonicalRepresentedTimeLimit
import Mathlib.Topology.Order.ProjIcc

/-!
# Actual closed-time local L2 limit in the Definition 1.1 path interface

Source PDF65 (6.6). Continuous projection to the physical interval extends
one jointly measurable Time-subtype representative to real time, agreeing
at EVERY point of the closed interval. Actual every-time local membership
and continuous quotient classes give exactly StrongLocalL2Path. No time
or spatial derivative of the clamped function is asserted.

The final wrapper derives this interface and ONE strict subsequence with
uniform local-L2 convergence on every positive REAL ball directly from
actual finite Euler construction data. No representative, compatibility,
continuity, pressure or PDE-limit oracle is assumed. Canonical vorticity
identification, the weak Euler limit and rough flows remain open. The
extension outside the physical interval is only a representative choice.
-/

noncomputable section
namespace EulerLean.Euler.RepresentedClosedTimeLimit
open Set Filter MeasureTheory CanonicalLocalTimeCompactness
open scoped ENNReal Topology

def extend (U : Time × Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  U (projIcc 0 1 zero_le_one t,x)

theorem extend_eq (U : Time × Plane → Plane) (t : Time) (x : Plane) :
    extend U t x=U (t,x) := by
  simp only [extend,projIcc_of_mem zero_le_one t.2]

theorem stronglyMeasurable_extend {U : Time × Plane → Plane} (hU : StronglyMeasurable U) :
    StronglyMeasurable (Function.uncurry (extend U)) := by
  exact hU.comp_measurable
    (((continuous_projIcc (h := zero_le_one)).measurable.comp measurable_fst).prodMk measurable_snd)

theorem strongLocalL2Path_extend {U : Time × Plane → Plane}
    (hU : ∀ (r : ℝ) (t : Time), MemLp (fun x => U (t,x)) 2
      (volume.restrict (Metric.ball (0:Plane) r)))
    (hc : ∀ r, Continuous (fun t => (hU r t).toLp (fun x => U (t,x)))) :
    StrongLocalL2Path (extend U) := by
  intro r hr
  have hm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : MemLp (extend U t) 2
      (volume.restrict (Metric.ball (0:Plane) r)) := by
    have he : extend U t=(fun x => U (⟨t,ht⟩,x)) := funext (extend_eq U ⟨t,ht⟩)
    rw [he]
    exact hU r ⟨t,ht⟩
  refine ⟨hm,?_⟩
  have heq (t : Time) : (hm t t.2).toLp (extend U t)=
      (hU r t).toLp (fun x => U (t,x)) := by
    apply MemLp.toLp_congr
    exact Eventually.of_forall (extend_eq U t)
  simpa only [heq] using hc r

theorem exists_common_strong_path {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a∉Metric.closedBall (0:Plane) R → w₀ b n a=0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
      ∃ hS : ∀ b, StrongLocalL2Path (u b), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ b (r : ℝ) (hr : 0<r),
          TendstoUniformly (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n))
            (hX b (φ n)) r hr t)
            (fun t : Time => ((hS b r hr).memLp t t.2).toLp (u b t)) atTop := by
  obtain ⟨U,hUm,hU,hUc,φ,hφ,hconv⟩ := CanonicalRepresentedTimeLimit.exists_common_representative
    hq w₀ h1 hTop hs X hX hM
  let u : B → ℝ → Plane → Plane := fun b => extend (U b)
  have hS (b : B) : StrongLocalL2Path (u b) := strongLocalL2Path_extend (hU b) (hUc b)
  refine ⟨u,fun b => stronglyMeasurable_extend (hUm b),hS,φ,hφ,?_⟩
  intro b r hr
  have heq (t : Time) : ((hS b r hr).memLp t t.2).toLp (u b t)=
      (hU b r t).toLp (fun x => U b (t,x)) := by
    apply MemLp.toLp_congr
    exact Eventually.of_forall (extend_eq (U b) t)
  simpa only [heq] using hconv b r hr

end EulerLean.Euler.RepresentedClosedTimeLimit
