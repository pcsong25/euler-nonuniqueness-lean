import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Genuine localized Lp bounds preserved by weak L2 limits

Source PDF65, recovering the vorticity bounds after weak extraction. Primary
geometric Hahn–Banach and Frechet–Riesz prove that a REAL Hilbert weak-inner
limit lies in any genuine closed convex set containing the sequence.

The Lp seminorm ball is proved closed in the STRONG L2 topology by primary
L2-to-in-measure, an actual a.e. subsequence, and raw Fatou. A dominated
observation measure keeps all representatives and a.e. identities valid;
this includes arbitrary temporal restrictions of spacetime measure.
Convexity follows from actual quotient a.e. addition/scaling identities and
raw Minkowski. Thus genuine weak L2 convergence preserves each localized
RAW Lp bound for p>=1, before any toReal or Lp membership conclusion.

No reflexivity, weak lower semicontinuity, norm convergence, localized bound
on the limit, or time-uniform Lq conclusion is assumed. Applying the lemma
to the actual finite Euler time-localized bounds remains separate.
-/

noncomputable section
namespace EulerLean.WeakL2LpBounds
open Set Filter
open scoped Topology

theorem mem_of_weak_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hc : Convex ℝ S) (hs : IsClosed S)
    {x : ℕ → H} {w : H} (hx : ∀ n, x n∈S)
    (hw : ∀ y, Tendsto (fun n => inner ℝ (x n) y) atTop (𝓝 (inner ℝ w y))) : w∈S := by
  by_contra hout
  obtain ⟨f,u,hSu,huf⟩ := geometric_hahn_banach_closed_point hc hs hout
  let y := (InnerProductSpace.toDual ℝ H).symm f
  have hrep (v : H) : f v=inner ℝ v y := by
    have hh := congrArg (fun F : StrongDual ℝ H => F v)
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply f)
    simpa only [InnerProductSpace.toDual_apply_apply,real_inner_comm] using hh.symm
  have hlim : Tendsto (fun n => f (x n)) atTop (𝓝 (f w)) := by
    simpa only [hrep] using hw y
  have hu : f w≤u := le_of_tendsto hlim (Eventually.of_forall fun n => (hSu (x n) (hx n)).le)
  exact huf.not_ge hu


open MeasureTheory
open scoped ENNReal

theorem isClosed_bound {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (hν : ν≤μ) (p C : ℝ≥0∞) :
    IsClosed {f : Lp ℝ 2 μ | eLpNorm f p ν≤C} := by
  apply IsSeqClosed.isClosed
  intro x w hx ht
  obtain ⟨φ,_hφ,hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => hx (φ n))
    (fun n => (Lp.aestronglyMeasurable (x (φ n))).mono_measure hν)
    (hae.filter_mono (ae_mono hν))

theorem convex_bound {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {p : ℝ≥0∞}
    (hν : ν≤μ) (hp : 1≤p) (C : ℝ≥0∞) : Convex ℝ {f : Lp ℝ 2 μ | eLpNorm f p ν≤C} := by
  intro x hx y hy a b ha hb hab
  have he : ((a • x+b • y:Lp ℝ 2 μ):α → ℝ)=ᵐ[μ] a • (x:α → ℝ)+b • (y:α → ℝ) :=
    (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul a x).add (Lp.coeFn_smul b y))
  change eLpNorm _ p ν≤C
  rw [eLpNorm_congr_ae (he.filter_mono (ae_mono hν))]
  have ht := eLpNorm_add_le (((Lp.aestronglyMeasurable x).mono_measure hν).const_smul a)
    (((Lp.aestronglyMeasurable y).mono_measure hν).const_smul b) hp
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg ha,Real.enorm_of_nonneg hb] at ht
  calc
    _ ≤ ENNReal.ofReal a*eLpNorm x p ν+ENNReal.ofReal b*eLpNorm y p ν := ht
    _ ≤ ENNReal.ofReal a*C+ENNReal.ofReal b*C := add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)
    _ = C := by rw [← add_mul,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]

theorem bound_of_weak_inner {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {p C : ℝ≥0∞}
    (hν : ν≤μ) (hp : 1≤p) {f : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ}
    (hbound : ∀ n, eLpNorm (f n) p ν≤C)
    (hweak : ∀ g, Tendsto (fun n => inner ℝ (f n) g) atTop (𝓝 (inner ℝ w g))) :
    eLpNorm w p ν≤C := mem_of_weak_inner (convex_bound hν hp C) (isClosed_bound hν p C) hbound hweak

end EulerLean.WeakL2LpBounds
