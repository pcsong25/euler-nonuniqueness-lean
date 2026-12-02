import EulerLean.Euler.CompactnessAETransfer

/-!
# Exact source-interface congruence for arbitrary finite Euler evolutions

The actual source FiniteInstabilityHypotheses transfer to another genuine
bounded Euler model on the SAME data through per-time AE vorticity equality.
The original tested integrabilities are transferred BEFORE the SAME fixed
signed gap. Every source radius/norm/initial convergence/time/test datum is
preserved literally; pressure equality is neither required nor asserted.

Conversely, a proved CompactnessConclusion for those models transfers to the
ORIGINAL finite evolutions by actual AE vorticity/velocity/inverse identities.
The common extraction, BOTH limiting evolutions, all their PDE/transport
conclusions and the fixed test/positive-time gap remain unchanged. Uniform
class convergence and terminal-uniform inverse exceptional measures use the
proved analytic congruence lemmas, never an uncountable AE intersection.
This proves congruence of the exact existing interface, not Proposition6.1:
the constructed-family compactness conclusion must be genuinely proved.
-/

noncomputable section
namespace EulerLean.Compactness
open Set Filter MeasureTheory
open scoped ENNReal Topology

section
variable {q:ℝ} {hq:1<q} {data:Branch→ℕ→Plane→ℝ}
  {e f:(κ:Branch)→(n:ℕ)→Euler.LagrangianEulerEvolution q hq (data κ n)}
  {ν φ:Plane→ℝ} {t₀ γ:ℝ} {times:ℕ→ℝ}

theorem FiniteInstabilityHypotheses.congr_evolutions
    (h:FiniteInstabilityHypotheses q hq data e ν φ t₀ γ times)
    (hω:∀κ n t,t∈Icc (0:ℝ) 1 → (e κ n).vorticity t=ᵐ[volume](f κ n).vorticity t) :
    FiniteInstabilityHypotheses q hq data f ν φ t₀ γ times where
  q_ge_three:=h.q_ge_three
  bounded_data:=h.bounded_data
  common_support:=h.common_support
  initial_bounds:=h.initial_bounds
  initial_l1:=h.initial_l1
  initial_lq:=h.initial_lq
  test_smooth:=h.test_smooth
  test_compact:=h.test_compact
  time_positive:=h.time_positive
  gap_positive:=h.gap_positive
  times_bounds:=h.times_bounds
  gap_integrable:=fun n↦(CompactnessAETransfer.tested_congr
    (hω Branch.trig n (times n) ⟨h.time_positive.le.trans (h.times_bounds n).1,(h.times_bounds n).2⟩)
    (hω Branch.quiet n (times n) ⟨h.time_positive.le.trans (h.times_bounds n).1,(h.times_bounds n).2⟩)
    (h.gap_integrable n)).1
  gap:=fun n↦(CompactnessAETransfer.signed_gap_congr
    (hω Branch.trig n (times n) ⟨h.time_positive.le.trans (h.times_bounds n).1,(h.times_bounds n).2⟩)
    (hω Branch.quiet n (times n) ⟨h.time_positive.le.trans (h.times_bounds n).1,(h.times_bounds n).2⟩)
    (h.gap_integrable n) (h.gap n)).2

theorem CompactnessConclusion.congr_evolutions
    (h:CompactnessConclusion q hq data e ν φ t₀ γ times)
    (hω:∀κ n t,t∈Icc (0:ℝ) 1 → (e κ n).vorticity t=ᵐ[volume](f κ n).vorticity t)
    (hu:∀κ n t,t∈Icc (0:ℝ) 1 → (e κ n).velocity t=ᵐ[volume](f κ n).velocity t)
    (hY:∀κ n t,t∈Icc (0:ℝ) 1 → (e κ n).inverseFlow t=ᵐ[volume](f κ n).inverseFlow t) :
    CompactnessConclusion q hq data f ν φ t₀ γ times := by
  obtain ⟨σ,hσ,limit,hprops,hL1,hLq,hU,hInv,t,ht,hlim,hI,hgap⟩:=h
  refine ⟨σ,hσ,limit,hprops,?_,?_,?_,?_,t,ht,hlim,hI,hgap⟩
  · exact fun κ↦(hL1 κ).congr_sequence (fun n↦hω κ (σ n))
  · exact fun κ↦(hLq κ).congr_sequence (fun n↦hω κ (σ n))
  · exact fun κ↦(hU κ).congr_sequence (fun n↦hu κ (σ n))
  · exact fun κ↦(hInv κ).congr_ae (fun n↦hY κ (σ n)) (fun _ _↦EventuallyEq.rfl)

end
end EulerLean.Compactness
