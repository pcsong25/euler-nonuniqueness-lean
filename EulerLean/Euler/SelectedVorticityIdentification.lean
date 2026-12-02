import EulerLean.Euler.SelectedAETransport
import EulerLean.Euler.CanonicalVelocityInjectivity

/-!
# Identify the ORIGINAL selected weak vorticity with exact transported vorticity

Source PDF65–67, the weak-limit identification in Lemma6.5. At almost every
physical time the given candidate and the actual transported vorticity have
the SAME canonical velocity. Genuine physical curl=2*pi*omega and smooth
compact distribution-test separation identify their L1 densities. For the
source candidate, its actual Lq sections and common finite carrier DERIVE
L1 membership and genuine kernel-row integrability before that argument.
No strong path, desired density equality or weak-star uniqueness is assumed.

Actual joint AE measurability of BOTH functions permits reverse Fubini via
measurable modifications; section equality alone is never promoted to joint
equality. An arbitrary candidate's exceptional time slices are not declared
strongly continuous. The actual transported representative is the strong
closed-time representative after identification, including its initial trace.

The final theorem applies to EVERY already selected strict subsequence and
its ORIGINAL joint-AE-measurable U/P with actual local-L2 convergence and weak
Euler identity, the legitimate preceding compactness outputs. It constructs
SAME U/P actual flow/transport/strong vorticity/renormalization/norm/Casimir
conclusions internally, then identifies EVERY canonical finite-carrier Lq
candidate. It selects no new subsequence, velocity, pressure or observable.
The candidate hypotheses are explicit preceding selected-limit properties,
not a replacement for proving source compactness. Generic arbitrary-drift
Sobolev-flow existence and the exact main theorem remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.SelectedVorticityIdentification
open Set Filter MeasureTheory Compactness BoundedEulerTimeAverages
open scoped ENNReal Topology

theorem ae_slices {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ ν) {W:ℝ→Plane→ℝ}
    (hW1:∀ᵐ t ∂timeMeasure,MemLp (W t) 1 volume)
    (hCan:∀ᵐ t ∂timeMeasure,∀ᵐ x ∂volume,
      Integrable (fun y↦W t y • kernel (x-y)) volume ∧ e.velocity t x=∫y,W t y • kernel (x-y)) :
    ∀ᵐ t ∂timeMeasure,W t=ᵐ[volume]e.vorticity t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hW1,hCan] with t ht h1 hc
  exact CanonicalVelocityInjectivity.of_canonical_rows h1
    (e.vorticity_l1.memLp t (Ioo_subset_Icc_self ht)) hc
    (e.canonical t (Ioo_subset_Icc_self ht)) EventuallyEq.rfl

theorem spacetime_eq {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ ν) {W:ℝ→Plane→ℝ}
    (hWm:AEStronglyMeasurable (Function.uncurry W) WeakEquation.spacetimeVolume)
    (hW1:∀ᵐ t ∂timeMeasure,MemLp (W t) 1 volume)
    (hCan:∀ᵐ t ∂timeMeasure,∀ᵐ x ∂volume,
      Integrable (fun y↦W t y • kernel (x-y)) volume ∧ e.velocity t x=∫y,W t y • kernel (x-y)) :
    Function.uncurry W=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry e.vorticity := by
  have hm:=e.vorticity_measurable
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hWm hm ⊢
  exact CanonicalWeakVelocityIdentification.ae_eq_of_ae_slices hWm hm (ae_slices e hW1 hCan)

theorem spacetime_eq_of_q_carrier {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ ν) {W:ℝ→Plane→ℝ} {S:ℝ}
    (hWm:AEStronglyMeasurable (Function.uncurry W) WeakEquation.spacetimeVolume)
    (hWq:∀ᵐ t ∂timeMeasure,MemLp (W t) (ENNReal.ofReal q) volume)
    (hs:∀ᵐ t ∂timeMeasure,∀ᵐ x ∂volume,x∉Metric.closedBall (0:Plane) S → W t x=0)
    (hCan:∀ᵐ t ∂timeMeasure,∀ᵐ x ∂volume,
      Integrable (fun y↦W t y • kernel (x-y)) volume ∧ e.velocity t x=∫y,W t y • kernel (x-y)) :
    Function.uncurry W=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry e.vorticity := by
  apply spacetime_eq e hWm _ hCan
  filter_upwards [hWq,hs] with t hq hs
  exact memLp_mono_exponent_of_ae_zero_outside Metric.isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne hs hq (one_le_ofReal_of_one_lt hq₁)

theorem spacetime_eq_of_canonical_field {q:ℝ} {hq₁:1<q} {ν:Plane→ℝ} (hq:2<q)
    (e:LagrangianEulerEvolution q hq₁ ν) {W:ℝ→Plane→ℝ} {S:ℝ}
    (hWm:AEStronglyMeasurable (Function.uncurry W) WeakEquation.spacetimeVolume)
    (hWq:∀ᵐ t ∂timeMeasure,MemLp (W t) (ENNReal.ofReal q) volume)
    (hs:∀ᵐ t ∂timeMeasure,∀ᵐ x ∂volume,x∉Metric.closedBall (0:Plane) S → W t x=0)
    (hCan:∀ᵐ t ∂timeMeasure,e.velocity t=ᵐ[volume]canonicalVelocity (W t)) :
    Function.uncurry W=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry e.vorticity := by
  have hW1:∀ᵐ t ∂timeMeasure,MemLp (W t) 1 volume:=by
    filter_upwards [hWq,hs] with t hq hs
    exact memLp_mono_exponent_of_ae_zero_outside Metric.isClosed_closedBall.measurableSet
      measure_closedBall_lt_top.ne hs hq (one_le_ofReal_of_one_lt hq₁)
  apply spacetime_eq e hWm hW1
  filter_upwards [hW1,hWq,hCan] with t h1 hqq ht
  filter_upwards [ht] with x hx
  exact ⟨integrable_vorticity_smul_kernel_of_two_lt hq h1 hqq x,hx⟩

theorem exists_identified_limit {B:Type*} {q:ℝ} {hq₁:1<q} (hq:3≤q)
    (data:B→ℕ→Plane→ℝ) (e:∀b n,LagrangianEulerEvolution q hq₁ (data b n))
    (hTop:∀b n,MemLp (data b n) ⊤ volume) {R M:ℝ}
    (hsupport:∀b n,tsupport (data b n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀b n,(eLpNorm (data b n) 1 volume).toReal+(eLpNorm (data b n) (ENNReal.ofReal q) volume).toReal≤M)
    (ν:B→Plane→ℝ) (hInit1:∀b,InitialLpConvergence (data b) (ν b) 1 le_rfl)
    (hInitq:∀b,InitialLpConvergence (data b) (ν b) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {σ:ℕ→ℕ} (hσ:StrictMono σ) (U:B→ℝ→Plane→Plane) (P:B→ℝ→Plane→ℝ)
    (hum:∀b,AEStronglyMeasurable (Function.uncurry (U b)) WeakEquation.spacetimeVolume)
    (hconv:∀b,UniformStrongLocalL2Convergence (fun n↦(e b (σ n)).velocity) (U b))
    (hP:∀b,WeakEquation.IsWeakEuler (U b) (P b)) :
    ∃limit:∀b,LagrangianEulerEvolution q hq₁ (ν b),
      (∀b,(limit b).velocity=U b ∧ (limit b).pressure=P b) ∧
      (∀b,Theorem12EvolutionConclusions (limit b)) ∧
      (∀b,UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity) (limit b).vorticity 1 le_rfl volume ∧
        UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity) (limit b).vorticity
          (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume) ∧
      (∀b,UniformLocalInverseConvergence (fun n↦(e b (σ n)).inverseFlow) (limit b).inverseFlow) ∧
      (∀b t,t∈Icc (0:ℝ) 1 → (limit b).vorticity t=ᵐ[volume](fun x↦ν b ((limit b).inverseFlow t x))) ∧
      ∀b (W:ℝ→Plane→ℝ) (S:ℝ),
        AEStronglyMeasurable (Function.uncurry W) WeakEquation.spacetimeVolume →
        (∀ᵐ t ∂timeMeasure,MemLp (W t) (ENNReal.ofReal q) volume) →
        (∀ᵐ t ∂timeMeasure,∀ᵐ x ∂volume,x∉Metric.closedBall (0:Plane) S → W t x=0) →
        (∀ᵐ t ∂timeMeasure,U b t=ᵐ[volume]canonicalVelocity (W t)) →
        Function.uncurry W=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry (limit b).vorticity := by
  obtain ⟨limit,hfields,hprops,hStrong,hInv,hComp,hWeak⟩:=SelectedAETransport.exists_same_fields
    hq data e hTop hsupport hM ν hInit1 hInitq hσ U P hum hconv hP
  refine ⟨limit,hfields,hprops,hStrong,hInv,hComp,?_⟩
  intro b W S hWm hWq hs hCan
  apply spacetime_eq_of_canonical_field (by linarith : 2<q) (limit b) (S:=S) hWm hWq hs
  simpa only [(hfields b).1] using hCan

end EulerLean.Euler.SelectedVorticityIdentification
