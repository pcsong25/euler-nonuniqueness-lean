import EulerLean.Euler.UniformLpWeakStar
import EulerLean.Euler.Invariants

/-!
# Explicit source weak-star meaning for the ORIGINAL evolution family

Source PDF64-67, Lemma6.3. Any supplied common extraction sigma is kept
LITERALLY for every source branch and every original finite evolution.
Actual uniform strong Lq convergence supplies ALL Bochner L1_t(L^{q′})
pairings through UniformLpWeakStar, with both spatial and temporal tested
integrabilities proved before the actual iterated-integral convergence.
No test, branch, velocity, vorticity representative or subsequence is changed.

The finite family is arbitrary in the actual Lagrangian Euler class; no
constructed-family, common infinity norm, selected joint coercion or pressure
equality is assumed. The strong convergence is an explicit analytic input,
discharged by the actual compactness/strong-transport construction. It is
not a new hypothesis of Proposition6.1 or Theorem1.2.

An actual evolution also has a genuinely finite uniform Lq bound derived
from its initial trace and exact MP transport, with the raw finite guard
proved before toReal. This exports the standard weak-star test meaning and
limit membership; it does not assert the whole named Lemma6.3, whose exact
source-level compactness/retained Sobolev bounds must be assembled separately.
Generic arbitrary-Sobolev flow Lemma6.4 remains outside this module.
-/

noncomputable section
namespace EulerLean.Euler.EvolutionWeakStarConvergence
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

theorem uniform_norm {q:ℝ} {hq:1<q} {ν:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq ν) :
    MemLp ν (ENNReal.ofReal q) volume ∧
      ∃M:ℝ,0≤M ∧ ∀t∈Icc (0:ℝ) 1,
        eLpNorm (e.vorticity t) (ENNReal.ofReal q) volume<⊤ ∧
          (eLpNorm (e.vorticity t) (ENNReal.ofReal q) volume).toReal≤M := by
  have hν1:MemLp ν 1 volume:=(memLp_congr_ae e.initialVorticity).mp (e.vorticity_l1.memLp 0 ⟨le_rfl,zero_le_one⟩)
  have hνq:MemLp ν (ENNReal.ofReal q) volume:=
    (memLp_congr_ae e.initialVorticity).mp (e.vorticity_lp.memLp 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨hνq,(eLpNorm ν (ENNReal.ofReal q) volume).toReal,ENNReal.toReal_nonneg,?_⟩
  intro t ht
  have he:=Invariants.eLpNorm_at_every_time e.regularLagrangianFlow e.exactTransport
    hν1.aestronglyMeasurable (ENNReal.ofReal q) t ht
  exact ⟨(e.vorticity_lp.memLp t ht).eLpNorm_lt_top,by rw [he]⟩

theorem vorticity_pairing {B:Type*} {q:ℝ} (hq:1<q)
    {data:B→ℕ→Plane→ℝ} (e:∀b n,LagrangianEulerEvolution q hq (data b n))
    {ν:B→Plane→ℝ} (limit:∀b,LagrangianEulerEvolution q hq (ν b)) {σ:ℕ→ℕ}
    (hStrong:∀b,UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity)
      (limit b).vorticity (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) volume) :
    ∀b,by
      let :Fact (1≤ENNReal.ofReal q):=⟨one_le_ofReal_of_one_lt hq⟩
      let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=
        ⟨one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent hq).symm.lt⟩
      exact ∀H:ℝ→Lp ℝ (ENNReal.ofReal (Real.conjExponent q)) (volume:Measure Plane),
        Integrable H ((volume:Measure ℝ).restrict (Icc 0 1)) →
        (∀n t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*(e b (σ n)).vorticity t x) volume) ∧
          (∀t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*(limit b).vorticity t x) volume) ∧
          (∀n,Integrable (fun t↦∫x,H t x*(e b (σ n)).vorticity t x)
            ((volume:Measure ℝ).restrict (Icc 0 1))) ∧
          Integrable (fun t↦∫x,H t x*(limit b).vorticity t x) ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
          Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*(e b (σ n)).vorticity t x) atTop
            (𝓝 (∫t in Icc (0:ℝ) 1,∫x,H t x*(limit b).vorticity t x)) := by
  intro b
  exact UniformLpWeakStar.weak_star_pairing hq (hStrong b)

end EulerLean.Euler.EvolutionWeakStarConvergence
