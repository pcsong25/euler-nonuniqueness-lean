import EulerLean.Euler.Proposition61
import EulerLean.Euler.EvolutionExponentConversion

/-!
# Prescribed-p witness supplied by the proved finite-instability criterion

Source PDF63/74. Proposition6.1 yields actual q=max(p,3) limit evolutions
from genuine finite-instability data. Proved weighted interpolation converts
those evolutions to the prescribed p while copying omega,u,P,F,Y literally.
The SAME real compact smooth test, signed gamma and physical positive time
therefore give exactly HasPositiveSignedGap for that prescribed-p pair.
Positive tested gap also proves actual AE distinction at a positive time.

The finite-instability hypothesis is explicit and is NOT constructed here.
There is no theorem asserting Theorem12Target, no assumed limiting evolution
or gap in that target, and no added hypothesis to the frozen main theorem.
Compact support of the limiting datum still comes from manuscript data.
-/

noncomputable section
namespace EulerLean.Euler.FiniteInstabilityWitness
open Set Filter MeasureTheory Compactness EvolutionExponentConversion
open scoped ENNReal Topology

theorem ae_distinct_of_signed_gap {p:ℝ} {hp:1<p} {ν:Plane→ℝ}
    {quiet trig:LagrangianEulerEvolution p hp ν} (h:HasPositiveSignedGap quiet trig) :
    ∃ t∈Ioc (0:ℝ) 1,¬trig.vorticity t=ᵐ[volume]quiet.vorticity t := by
  obtain ⟨t,ht,φ,hφ,hc,γ,hγ,hI,hgap⟩:=h
  refine ⟨t,ht,?_⟩
  intro he
  have hz:(∫x,φ x*(trig.vorticity t x-quiet.vorticity t x))=0 := by
    trans ∫x:Plane,(0:ℝ)
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [hx,sub_self,mul_zero]
    · exact integral_zero _ _
  rw [hz] at hgap
  exact (not_le_of_gt hγ) hgap

theorem prescribed_pair {p:ℝ} (hp:1<p)
    {data:Branch→ℕ→Plane→ℝ}
    {e:(κ:Branch)→(n:ℕ)→LagrangianEulerEvolution (max p 3)
      (hp.trans_le (le_max_left p 3)) (data κ n)}
    {ν φ:Plane→ℝ} {t₀ γ:ℝ} {times:ℕ→ℝ}
    (h:FiniteInstabilityHypotheses (max p 3) (hp.trans_le (le_max_left p 3))
      data e ν φ t₀ γ times) :
    MemLp ν 1 volume ∧ MemLp ν (ENNReal.ofReal p) volume ∧
      ∃ quiet trig:LagrangianEulerEvolution p hp ν,
        Theorem12EvolutionConclusions quiet ∧ Theorem12EvolutionConclusions trig ∧
        HasPositiveSignedGap quiet trig := by
  obtain ⟨σ,hσ,limit,hprops,h1,hq,hu,hInv,t,ht,hlim,hI,hgap⟩:=Proposition61.compactness h
  let quiet:=from_max_three hp (limit Branch.quiet)
  let trig:=from_max_three hp (limit Branch.trig)
  have hνp:MemLp ν (ENNReal.ofReal p) volume:=
    (memLp_congr_ae quiet.initialVorticity).mp (quiet.vorticity_lp.memLp 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨(h.initial_l1 Branch.quiet).limit_memLp,hνp,quiet,trig,
    from_max_three_conclusions hp (limit Branch.quiet),
    from_max_three_conclusions hp (limit Branch.trig),t,⟨h.time_positive.trans_le ht.1,ht.2⟩,
    φ,h.test_smooth,h.test_compact,γ,h.gap_positive,hI,hgap⟩

end EulerLean.Euler.FiniteInstabilityWitness
