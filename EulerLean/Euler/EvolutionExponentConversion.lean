import EulerLean.Euler.EvolutionConsequences
import EulerLean.Euler.UniformWeightedInterpolation

/-!
# Exact prescribed-exponent conversion of genuine Euler evolutions

Source PDF3-4 and Section6.4. A genuinely constructed evolution at a real
exponent q retains its L1 path. The proved weighted interpolation theorem
therefore supplies the actual strong Lp path when 1<p<=q, including p=q.
Every represented field omega,u,P,X,Y is copied LITERALLY, as are all actual
measurability, canonical, weak Euler, initial, inverse-flow and transport
certificates. No new field, pressure, flow or representative is selected.

The manuscript specialization is EXACTLY q=max(p,3); the required p<=q is
derived from that maximum, never inferred merely from q>=3. Actual strong
q vorticity proves the additional evolution conclusions for the SAME
prescribed-p object. Genuine uniform strong L1/Lq convergence also gives
uniform strong Lp convergence with one index before all times, by the same
proved weighted interpolation and without a support or infinity hypothesis.
This converts already existing evolutions, not an existence/nonuniqueness
assumption or a complete manuscript construction.
-/

noncomputable section
namespace EulerLean.Euler.EvolutionExponentConversion
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

def lower {p q : ℝ} {hp : 1 < p} {hq : 1 < q} {ν : Plane → ℝ}
    (hpq : p ≤ q) (e : LagrangianEulerEvolution q hq ν) : LagrangianEulerEvolution p hp ν where
  vorticity := e.vorticity
  velocity := e.velocity
  pressure := e.pressure
  flow := e.flow
  inverseFlow := e.inverseFlow
  vorticity_measurable := e.vorticity_measurable
  velocity_measurable := e.velocity_measurable
  vorticity_l1 := e.vorticity_l1
  vorticity_lp := e.vorticity_l1.interpolate_one hp hpq e.vorticity_lp
  canonical := e.canonical
  regularLagrangianFlow := e.regularLagrangianFlow
  exactTransport := e.exactTransport
  initialVorticity := e.initialVorticity
  weakEuler := e.weakEuler

theorem lower_fields {p q : ℝ} {hp : 1 < p} {hq : 1 < q} {ν : Plane → ℝ}
    (hpq : p ≤ q) (e : LagrangianEulerEvolution q hq ν) :
    (lower (hp := hp) hpq e).vorticity = e.vorticity ∧
      (lower (hp := hp) hpq e).velocity = e.velocity ∧
      (lower (hp := hp) hpq e).pressure = e.pressure ∧
      (lower (hp := hp) hpq e).flow = e.flow ∧
      (lower (hp := hp) hpq e).inverseFlow = e.inverseFlow := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem lower_conclusions {p q : ℝ} {hp : 1 < p} {hq : 1 < q} {ν : Plane → ℝ}
    (hq₂ : 2 < q) (hpq : p ≤ q) (e : LagrangianEulerEvolution q hq ν) :
    Theorem12EvolutionConclusions (lower (hp := hp) hpq e) :=
  (lower (hp := hp) hpq e).theorem12Conclusions_of_strongLq hq₂ e.vorticity_lp

def from_max_three {p : ℝ} (hp : 1 < p) {ν : Plane → ℝ}
    (e : LagrangianEulerEvolution (max p 3) (hp.trans_le (le_max_left p 3)) ν) :
    LagrangianEulerEvolution p hp ν := lower (le_max_left p 3) e

theorem from_max_three_conclusions {p : ℝ} (hp : 1 < p) {ν : Plane → ℝ}
    (e : LagrangianEulerEvolution (max p 3) (hp.trans_le (le_max_left p 3)) ν) :
    Theorem12EvolutionConclusions (from_max_three hp e) :=
  lower_conclusions (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_right p 3)) (le_max_left p 3) e

theorem uniformStrongLp_to_prescribed {p : ℝ} (hp : 1 < p) {ν : Plane → ℝ}
    (e : LagrangianEulerEvolution (max p 3) (hp.trans_le (le_max_left p 3)) ν)
    {f : ℕ → ℝ → Plane → ℝ}
    (h1 : UniformStrongLpConvergence f e.vorticity 1 le_rfl volume)
    (hqq : UniformStrongLpConvergence f e.vorticity (ENNReal.ofReal (max p 3))
      (one_le_ofReal_of_one_lt (hp.trans_le (le_max_left p 3))) volume) :
    UniformStrongLpConvergence f (from_max_three hp e).vorticity (ENNReal.ofReal p)
      (one_le_ofReal_of_one_lt hp) volume :=
  h1.interpolate_one hp (le_max_left p 3) hqq

end EulerLean.Euler.EvolutionExponentConversion
