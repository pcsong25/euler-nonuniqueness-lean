import EulerLean.Euler.SelectedAETransport
import EulerLean.Euler.WeakStarUniqueness
import EulerLean.Euler.UniformCanonicalTopConvergence

/-!
# Source Lemma6.5: EVERY preceding selected limit has strong exact transport

Source PDF64–67, especially (6.10) and the explicit renormalized identity.
The inputs are the original bounded two-branch Euler family, its source
common carrier/norm/strong-initial data, and ANY already chosen strict
subsequence with its actual local-L2 U/P weak Euler limits. Only joint AE
measurability of U is required. No new extraction, limiting flow, inverse,
strong vorticity, transport or candidate identity is an input.

The candidate W is ANY jointly AE measurable weak-star vorticity limit in
the actual Bochner L1_t(Lq-prime) test sense. Its spatial Lq membership is
required only AE in time. Genuine scalar temporal tested integrability is
part of the explicit weak-star meaning. There is NO extra candidate carrier,
canonicality, strong time path, EVERY-time tested-integrability, desired
equality or separately assumed weak-L2-class hypothesis. The proved general
weak-star uniqueness theorem identifies W with the actual strong transported
representative using countable dense spatial tests and genuine time set
integrals. Arbitrary null time slices of W remain arbitrary.

Actual inverse composition yields (6.10) for the SAME original selected
sequence, in strong closed-time L1 AND Lq. The supplied U/P are kept LITERAL;
the actual maps give exact invertible MP transport. All initially finite
vorticity norms, absolutely integrable Casimirs and the renormalized transport
identity follow for that same actual evolution. The additional sourcePDF67
consequence C_t L-infinity velocity convergence is proved for the ORIGINAL
velocity representatives, with one index before all times. No uniform
vorticity-infinity norm or global individual velocity-L2 assumption is used.
This does not certify generic arbitrary-drift Lemma6.4 or construct the
finite instability/nonunique pair required by the exact main theorem.
-/

noncomputable section
namespace EulerLean.Euler
open Set Filter MeasureTheory Compactness BoundedEulerTimeAverages FiniteEulerStrongTransport
open scoped ENNReal Topology

theorem lemma_6_5 {q:ℝ} (hq:3≤q)
    (data:Branch→ℕ→Plane→ℝ)
    (e:∀κ n,LagrangianEulerEvolution q (one_lt_of_three_le hq) (data κ n))
    (hTop:∀κ n,MemLp (data κ n) ⊤ volume) {R M:ℝ}
    (hsupport:∀κ n,tsupport (data κ n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀κ n,(eLpNorm (data κ n) 1 volume).toReal+(eLpNorm (data κ n) (ENNReal.ofReal q) volume).toReal≤M)
    (ν:Plane→ℝ) (hInit1:∀κ,InitialLpConvergence (data κ) ν 1 le_rfl)
    (hInitq:∀κ,InitialLpConvergence (data κ) ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)))
    {σ:ℕ→ℕ} (hσ:StrictMono σ) (U:Branch→ℝ→Plane→Plane) (P:Branch→ℝ→Plane→ℝ)
    (hum:∀κ,AEStronglyMeasurable (Function.uncurry (U κ)) WeakEquation.spacetimeVolume)
    (hconv:∀κ,UniformStrongLocalL2Convergence (fun n↦(e κ (σ n)).velocity) (U κ))
    (hP:∀κ,WeakEquation.IsWeakEuler (U κ) (P κ))
    (W:Branch→ℝ→Plane→ℝ)
    (hWm:∀κ,AEStronglyMeasurable (Function.uncurry (W κ)) WeakEquation.spacetimeVolume)
    (hWq:∀κ,∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc 0 1),MemLp (W κ t) (ENNReal.ofReal q) volume)
    (hWeak:∀κ,by
      let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=
        ⟨one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent (one_lt_of_three_le hq)).symm.lt⟩
      exact ∀H:ℝ→Lp ℝ (ENNReal.ofReal (Real.conjExponent q)) (volume:Measure Plane),
        Integrable H ((volume:Measure ℝ).restrict (Icc 0 1)) →
        Integrable (fun t↦∫x,H t x*W κ t x) ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
        Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*(e κ (σ n)).vorticity t x) atTop
          (𝓝 (∫t in Icc (0:ℝ) 1,∫x,H t x*W κ t x))) :
    ∃limit:Branch→LagrangianEulerEvolution q (one_lt_of_three_le hq) ν,
      (∀κ,(limit κ).velocity=U κ ∧ (limit κ).pressure=P κ) ∧
      (∀κ,Function.uncurry (W κ)=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry (limit κ).vorticity) ∧
      (∀κ,UniformStrongLpConvergence (fun n↦(e κ (σ n)).vorticity) (limit κ).vorticity 1 le_rfl volume ∧
        UniformStrongLpConvergence (fun n↦(e κ (σ n)).vorticity) (limit κ).vorticity
          (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume ∧
        UniformStrongLpConvergence (fun n↦(e κ (σ n)).velocity) (U κ) ⊤ le_top volume) ∧
      (∀κ t,t∈Icc (0:ℝ) 1 → (limit κ).vorticity t=ᵐ[volume](fun x↦ν ((limit κ).inverseFlow t x))) ∧
      (∀κ,Theorem12EvolutionConclusions (limit κ)) ∧
      ∀κ,UniformLocalInverseConvergence (fun n↦(e κ (σ n)).inverseFlow) (limit κ).inverseFlow := by
  obtain ⟨limit,hfields,hprops,hStrong,hInv,hComp,hID⟩:=SelectedAETransport.exists_same_fields
    hq data e hTop hsupport hM (fun _↦ν) hInit1 hInitq hσ U P hum hconv hP
  have hWID (κ:Branch):Function.uncurry (W κ)=ᵐ[WeakEquation.spacetimeVolume]
      Function.uncurry (limit κ).vorticity:=
    (WeakStarUniqueness.spacetime_eq (one_lt_of_three_le hq) (hStrong κ).2
      (limit κ).vorticity_measurable (hWm κ) (hWq κ) (hWeak κ)).symm
  refine ⟨limit,hfields,hWID,?_,hComp,hprops,hInv⟩
  intro κ
  refine ⟨(hStrong κ).1,(hStrong κ).2,?_⟩
  have ht:=UniformCanonicalTopConvergence.uniform_top (by linarith : 2<q)
    (hStrong κ).1 (hStrong κ).2 (fun n↦(e κ (σ n)).canonical) (limit κ).canonical
  simpa only [(hfields κ).1] using ht

end EulerLean.Euler
