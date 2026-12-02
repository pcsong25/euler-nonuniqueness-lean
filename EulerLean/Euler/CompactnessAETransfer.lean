import EulerLean.Euler.CanonicalContinuity
import EulerLean.Euler.Compactness

/-!
# Exact AE transfer of source compactness and the SAME signed observable

Actual EVERY-time representative equality transfers the genuine strong
quotient paths and their uniform convergence, without requiring one spatial
null set common to all times. Genuine exceptional-set AE equality transfers
the literal terminal-uniform inverse convergence predicate while preserving
its ONE index before ALL terminal times. No new subsequence is selected.

The fixed signed observable is transferred only AFTER its actual tested
integrability is supplied, and preserves the SAME test, sign and gap. These
analytic congruence lemmas combine with BoundedEvolutionFactory to restore
arbitrary bounded source evolutions from actual constructed models. They
assume no PDE, limiting flow or desired compactness theorem.
-/

noncomputable section
namespace EulerLean.Compactness
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem UniformStrongLpConvergence.congr_sequence {E:Type*} [NormedAddCommGroup E]
    {f f':ℕ→ℝ→Plane→E} {g:ℝ→Plane→E} {p:ℝ≥0∞} {hp:1≤p} {μ:Measure Plane}
    (h:UniformStrongLpConvergence f g p hp μ)
    (he:∀n t,t∈Icc (0:ℝ) 1 → f n t=ᵐ[μ]f' n t) :
    UniformStrongLpConvergence f' g p hp μ := by
  let hs (n:ℕ):Euler.StrongLpPath (f' n) p hp μ:=(h.sequence_path n).congr_ae (he n)
  refine ⟨hs,h.limit_path,?_⟩
  intro ε hε
  filter_upwards [h.uniform ε hε] with n hn
  intro t ht
  have hEq:((hs n).memLp t ht).toLp (f' n t)=((h.sequence_path n).memLp t ht).toLp (f n t):=
    MemLp.toLp_congr _ _ (he n t ht).symm
  rw [hEq]
  exact hn t ht

theorem UniformStrongLocalL2Convergence.congr_sequence
    {f f':ℕ→ℝ→Plane→Plane} {g:ℝ→Plane→Plane}
    (h:UniformStrongLocalL2Convergence f g)
    (he:∀n t,t∈Icc (0:ℝ) 1 → f n t=ᵐ[volume]f' n t) :
    UniformStrongLocalL2Convergence f' g := by
  intro R hR
  exact (h R hR).congr_sequence (fun n t ht↦(he n t ht).filter_mono (ae_mono Measure.restrict_le_self))

theorem UniformLocalInverseConvergence.congr_ae
    {f f':ℕ→ℝ→Plane→Plane} {g g':ℝ→Plane→Plane}
    (h:UniformLocalInverseConvergence f g)
    (hf:∀n t,t∈Icc (0:ℝ) 1 → f n t=ᵐ[volume]f' n t)
    (hg:∀t,t∈Icc (0:ℝ) 1 → g t=ᵐ[volume]g' t) :
    UniformLocalInverseConvergence f' g' := by
  intro R hR ε hε δ hδ
  filter_upwards [h R hR ε hε δ hδ] with n hn
  intro t ht
  have he:{x|x∈Metric.ball (0:Plane) R ∧ ε<‖f n t x-g t x‖}=ᵐ[volume]
      {x|x∈Metric.ball (0:Plane) R ∧ ε<‖f' n t x-g' t x‖}:=by
    filter_upwards [hf n t ht,hg t ht] with x hx hy
    apply propext
    change (x∈Metric.ball (0:Plane) R ∧ ε<‖f n t x-g t x‖) ↔
      (x∈Metric.ball (0:Plane) R ∧ ε<‖f' n t x-g' t x‖)
    rw [hx,hy]
  rw [← measure_congr he]
  exact hn t ht

namespace CompactnessAETransfer

theorem tested_congr {φ fplus fminus gplus gminus:Plane→ℝ}
    (hp:fplus=ᵐ[volume]gplus) (hm:fminus=ᵐ[volume]gminus)
    (hI:Integrable (fun x↦φ x*(fplus x-fminus x)) volume) :
    Integrable (fun x↦φ x*(gplus x-gminus x)) volume ∧
      (∫x,φ x*(fplus x-fminus x))=∫x,φ x*(gplus x-gminus x) := by
  have he:(fun x↦φ x*(fplus x-fminus x))=ᵐ[volume](fun x↦φ x*(gplus x-gminus x)):=by
    filter_upwards [hp,hm] with x hx hy
    rw [hx,hy]
  exact ⟨hI.congr he,integral_congr_ae he⟩

theorem signed_gap_congr {φ fplus fminus gplus gminus:Plane→ℝ} {γ:ℝ}
    (hp:fplus=ᵐ[volume]gplus) (hm:fminus=ᵐ[volume]gminus)
    (hI:Integrable (fun x↦φ x*(fplus x-fminus x)) volume)
    (hgap:γ≤∫x,φ x*(fplus x-fminus x)) :
    Integrable (fun x↦φ x*(gplus x-gminus x)) volume ∧
      γ≤∫x,φ x*(gplus x-gminus x) := by
  obtain ⟨hi,he⟩:=tested_congr hp hm hI
  exact ⟨hi,he ▸ hgap⟩

end CompactnessAETransfer
end EulerLean.Compactness
