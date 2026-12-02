import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A genuine auxiliary closed-time spatial extension

The PRIMARY continuous projection onto [0,T] extends a closed-time
continuous center and actual field data by freezing only TIME at each
endpoint. A moving OPEN spatial ball then gives an OPEN all-time tube.
Continuity of the original field or any ACTUAL spatial jet on the closed
physical time tube transfers to this auxiliary open tube. Each spatial
slice is literally the original slice at the clamped time, so its actual
iterated Frechet derivatives agree without any differentiability input.

Original closed-slab values are exact, including T=0. No time derivative,
C1 behavior at either clamp endpoint, negative-time jet of the ORIGINAL
field, Euler extension or regularity certificate is assumed or asserted.
-/

noncomputable section
namespace EulerLean.ClosedTimeSpatialExtension
open Set
open scoped Topology

variable {T : ℝ}

def extend {A : Type*} (hT : 0 ≤ T) (b : ℝ → A) (t : ℝ) : A :=
  b (projIcc 0 T hT t)

def extendField {E F : Type*} (hT : 0 ≤ T) (F₀ : ℝ × E → F) (p : ℝ × E) : F :=
  F₀ (projIcc 0 T hT p.1,p.2)

theorem extend_eq {A : Type*} (hT : 0 ≤ T) (b : ℝ → A)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : extend hT b t=b t := by
  simp only [extend,projIcc_of_mem hT ht]

theorem extendField_eq_on {E F : Type*} (hT : 0 ≤ T) (F₀ : ℝ × E → F) :
    EqOn (extendField hT F₀) F₀ (Icc (0 : ℝ) T ×ˢ univ) := by
  intro p hp
  simp only [extendField,projIcc_of_mem hT hp.1]

theorem continuous_extend {A : Type*} [TopologicalSpace A] (hT : 0 ≤ T)
    {b : ℝ → A} (hb : ContinuousOn b (Icc (0 : ℝ) T)) : Continuous (extend hT b) :=
  hb.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
    (fun t => (projIcc 0 T hT t).property)

theorem isOpen_tube {E : Type*} [PseudoMetricSpace E] (hT : 0 ≤ T)
    {b : ℝ → E} (hb : ContinuousOn b (Icc (0 : ℝ) T)) (r : ℝ) :
    IsOpen {p : ℝ × E | p.2 ∈ Metric.ball (extend hT b p.1) r} := by
  change IsOpen {p : ℝ × E | dist p.2 (extend hT b p.1) < r}
  exact isOpen_lt (continuous_snd.dist ((continuous_extend hT hb).comp continuous_fst)) continuous_const

theorem continuousOn_extendField {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    (hT : 0 ≤ T) {b : ℝ → E} {r : ℝ} {F₀ : ℝ × E → F}
    (hF : ContinuousOn F₀ {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) r}) :
    ContinuousOn (extendField hT F₀) {p : ℝ × E | p.2 ∈ Metric.ball (extend hT b p.1) r} := by
  have hc : Continuous (fun p : ℝ × E => ((projIcc 0 T hT p.1 : ℝ),p.2)) :=
    ((continuous_subtype_val.comp ((continuous_projIcc (h := hT)).comp continuous_fst)).prodMk
      continuous_snd)
  exact hF.comp hc.continuousOn (fun p hp => ⟨(projIcc 0 T hT p.1).property,hp⟩)

section SpatialJets
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem spatial_jet_eq (hT : 0 ≤ T) (F₀ : ℝ × E → F) (m : ℕ) (t : ℝ) (x : E) :
    iteratedFDeriv ℝ m (fun y => extendField hT F₀ (t,y)) x=
      iteratedFDeriv ℝ m (fun y => F₀ (projIcc 0 T hT t,y)) x := rfl

theorem continuousOn_spatial_jet (hT : 0 ≤ T) {b : ℝ → E} {r : ℝ} {F₀ : ℝ × E → F}
    (m : ℕ) (hF : ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m (fun y => F₀ (p.1,y)) p.2)
      {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b p.1) r}) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m
      (fun y => extendField hT F₀ (p.1,y)) p.2)
      {p : ℝ × E | p.2 ∈ Metric.ball (extend hT b p.1) r} :=
  continuousOn_extendField hT hF

theorem contDiffOn_slice (hT : 0 ≤ T) {b : ℝ → E} {r : ℝ} {F₀ : ℝ × E → F}
    (hF : ∀ t ∈ Icc (0 : ℝ) T, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F₀ (t,y)) (Metric.ball (b t) r)) :
    ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => extendField hT F₀ (t,y))
      (Metric.ball (extend hT b t) r) :=
  fun t => hF (projIcc 0 T hT t) (projIcc 0 T hT t).property

end SpatialJets
end EulerLean.ClosedTimeSpatialExtension
