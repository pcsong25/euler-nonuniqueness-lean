import EulerLean.Euler.BoundedDataContinuity
import EulerLean.Euler.CanonicalRegularFlow
import EulerLean.Euler.EvolutionCanonicalFlow

/-!
# Whole-sequence uniform canonical flow dependence for bounded data

Source PDF67–68, the classical-flow step toward Corollary6.6. Actual
bounded compact initial data converge strongly in L1/Lq, q>=3, and have
common initial L1/Lq and L1/L-infinity bounds. An actual target evolution
from the same limiting bounded compact datum is given. No field convergence,
flow convergence, common modulus or selected limiting flow is assumed.

The proved whole-sequence vorticity convergence gives true uniform
convergence of the actual canonical fields. Exact Lagrangian transport
conserves the actual initial L1 and L-infinity norms, yielding ONE common
speed and Osgood modulus. The audited genuine classical ODE comparison
then gives uniform convergence over ALL labels and BOTH physical times.
The same convergence includes the canonical forward and inverse maps.

These are the continuous canonical representatives. Arbitrary stored RLF
maps agree with them only on the common conull sets proved in
EvolutionCanonicalFlow; pointwise uniform convergence of arbitrary stored
representatives is not asserted. The common initial infinity bound is
explicit, as supplied by a fixed finite disk family. Tagged support,
Hausdorff convergence, moments and crossing continuity are still separate
source6.6 steps. No full named corollary is claimed here.
-/

noncomputable section
namespace EulerLean.Euler.BoundedDataFlowContinuity
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

theorem twoTime {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:InitialLpConvergence data ν 1 le_rfl)
    (hInitq:InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁)) :
    TendstoUniformlyOn (fun n (p:ℝ×ℝ×Plane)↦canonicalTwoTimeFlow (e n).vorticity p.1 p.2.1 p.2.2)
      (fun p↦canonicalTwoTimeFlow target.vorticity p.1 p.2.1 p.2.2) atTop
      (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ univ)) := by
  have hStrong:=BoundedDataContinuity.whole_sequence hq e hTop hsupport hM target hνTop hcν hInit1 hInitq
  let K:=max L ((eLpNorm ν 1 volume).toReal+(eLpNorm ν ⊤ volume).toReal)
  have hK:0≤K:=(add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (le_max_right _ _)
  let U:ℝ:=(2*Real.pi+1)*K
  let A:ℝ:=1+2*U
  let C:ℝ:=(28*Real.pi+8)*K
  have hU:0≤U:=by dsimp only [U]; positivity
  have hA:0<A:=by dsimp only [A]; positivity
  have hA1:1≤A:=by dsimp only [A]; linarith
  have hC:0≤C:=by dsimp only [C]; positivity
  have h1 (n:ℕ):=hInit1.sequence_memLp n
  have h3 (n:ℕ):StrongLpPath (e n).vorticity 3 (by norm_num) volume:=by
    simpa only [ENNReal.ofReal_ofNat] using (e n).vorticity_l1.interpolate_one (by norm_num : (1:ℝ)<3) hq (e n).vorticity_lp
  have ht3:StrongLpPath target.vorticity 3 (by norm_num) volume:=by
    simpa only [ENNReal.ofReal_ofNat] using target.vorticity_l1.interpolate_one (by norm_num : (1:ℝ)<3) hq target.vorticity_lp
  have hN (n:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):MemLp ((e n).vorticity t) ⊤ volume ∧
      (eLpNorm ((e n).vorticity t) 1 volume).toReal+(eLpNorm ((e n).vorticity t) ⊤ volume).toReal≤K:=by
    have hh:=EvolutionCanonicalFlow.norm_bounds (e n) (h1 n) (hTop n) t ht
    exact ⟨hh.1,hh.2.le.trans ((hL n).trans (le_max_left _ _))⟩
  have hT (t:ℝ) (ht:t∈Icc (0:ℝ) 1):MemLp (target.vorticity t) ⊤ volume ∧
      (eLpNorm (target.vorticity t) 1 volume).toReal+(eLpNorm (target.vorticity t) ⊤ volume).toReal≤K:=by
    have hh:=EvolutionCanonicalFlow.norm_bounds target hInit1.limit_memLp hνTop t ht
    exact ⟨hh.1,hh.2.le.trans (le_max_right _ _)⟩
  apply Osgood.tendstoUniformlyOn_twoTimeFlow_fields
    (F:=fun t↦canonicalVelocity (target.vorticity t))
    (Fn:=fun n t↦canonicalVelocity ((e n).vorticity t)) hU hA hC (le_refl A)
    (continuousOn_canonicalVelocity_spacetime target.vorticity_l1 ht3 (fun t ht↦(hT t ht).1))
    (fun n↦continuousOn_canonicalVelocity_spacetime (e n).vorticity_l1 (h3 n) (fun t ht↦(hN n t ht).1))
    (fun t ht x↦norm_canonicalVelocity_le_uniform_one_top
      (target.vorticity_l1.memLp t ht) (hT t ht).1 (hT t ht).2 x)
    (fun n t ht x↦norm_canonicalVelocity_le_uniform_one_top
      ((e n).vorticity_l1.memLp t ht) (hN n t ht).1 (hN n t ht).2 x)
    (fun t ht x y hxy↦Osgood.canonicalVelocity_sub_le_osgood
      (target.vorticity_l1.memLp t ht) (hT t ht).1 (hT t ht).2 hA1 x y hxy)
    (fun n t ht x y hxy↦Osgood.canonicalVelocity_sub_le_osgood
      ((e n).vorticity_l1.memLp t ht) (hN n t ht).1 (hN n t ht).2 hA1 x y hxy)
  exact tendstoUniformlyOn_canonicalVelocity_of_uniformStrongLp (by linarith : 2<q) hStrong.1 hStrong.2.1

/-- Restricting the same two-time convergence gives both continuous canonical maps. -/
lemma forward_inverse_of_twoTime {ωn : ℕ → ℝ → Plane → ℝ} {ω : ℝ → Plane → ℝ}
    (h : TendstoUniformlyOn
      (fun n (p : ℝ × ℝ × Plane) ↦ canonicalTwoTimeFlow (ωn n) p.1 p.2.1 p.2.2)
      (fun p ↦ canonicalTwoTimeFlow ω p.1 p.2.1 p.2.2) atTop
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Plane) ↦ CanonicalRegularFlow.forward (ωn n) p.1 p.2)
      (fun p ↦ CanonicalRegularFlow.forward ω p.1 p.2) atTop (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    TendstoUniformlyOn
      (fun n (p : ℝ × Plane) ↦ CanonicalRegularFlow.inverse (ωn n) p.1 p.2)
      (fun p ↦ CanonicalRegularFlow.inverse ω p.1 p.2) atTop (Icc (0 : ℝ) 1 ×ˢ univ) := by
  constructor
  · have hc := (h.comp (fun p : ℝ × Plane ↦ (p.1, 0, p.2))).mono
      (show Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane) ⊆
        (fun p : ℝ × Plane ↦ (p.1, 0, p.2)) ⁻¹'
          (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) from
        fun p hp ↦ ⟨hp.1, by norm_num, hp.2⟩)
    exact hc
  · have hc := (h.comp (fun p : ℝ × Plane ↦ (0, p.1, p.2))).mono
      (show Icc (0 : ℝ) 1 ×ˢ (univ : Set Plane) ⊆
        (fun p : ℝ × Plane ↦ (0, p.1, p.2)) ⁻¹'
          (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) from
        fun p hp ↦ ⟨by norm_num, hp.1, hp.2⟩)
    exact hc

end EulerLean.Euler.BoundedDataFlowContinuity
