import EulerLean.Euler.Proposition61
import EulerLean.Euler.EvolutionWeakStarConvergence
import EulerLean.Euler.EvolutionWeakJacobian

/-!
# Source-data compactness of the ORIGINAL canonical Euler family

Source PDF64–65, Lemma6.3. The inputs are actual arbitrary bounded-data
Lagrangian Euler evolutions, one common initial support ball, the genuine
uniform initial L1/Lq bound, and strong initial L1/Lq convergence, with q>=3.
No instability, observable gap, limiting PDE, selected gradient, flow,
pressure, compactness conclusion or norm bound for the initial limit is an
input. One common strict extraction is chosen BEFORE all countable branches,
real observation balls, physical times and Bochner weak-star test functions.

Actual bounded-class uniqueness first identifies the original evolutions
with the constructed models. The actual common-limit construction is used
ONCE. Strong vorticity, local strong velocity and inverse convergence are
transferred back to the ORIGINAL finite representatives. Genuine strong
initial convergence proves the limit norm bound before it is used. The
weak-star conclusion quantifies over EVERY genuine L1_t(Lq-prime) test,
with both spatial and temporal tested integrabilities preceding convergence.

The SAME actual limit evolution supplies unforced Euler, initial canonical
velocity, zero divergence, bounded speed and ONE jointly measurable weak
Jacobian with every-time finite-q bound and a genuine temporal L1 cost.
The transparent Conclusion structure packages only these proved outputs;
no such certificate is assumed by exists_limit. The limit's stored pressure
is constructed, with no claim of equality to arbitrary finite pressures.
The generic arbitrary-Sobolev-drift Lemma6.4 and the exact main nonuniqueness
theorem remain separate obligations; this file does not certify them.
-/

noncomputable section
namespace EulerLean.Euler.SourceVelocityCompactness
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

def WeakStarPairings {q:ℝ} (hq:1<q) (fn:ℕ→ℝ→Plane→ℝ) (f:ℝ→Plane→ℝ) : Prop := by
  let :Fact (1≤ENNReal.ofReal q):=⟨one_le_ofReal_of_one_lt hq⟩
  let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=
    ⟨one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent hq).symm.lt⟩
  exact ∀H:ℝ→Lp ℝ (ENNReal.ofReal (Real.conjExponent q)) (volume:Measure Plane),
    Integrable H ((volume:Measure ℝ).restrict (Icc 0 1)) →
    (∀n t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*fn n t x) volume) ∧
      (∀t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*f t x) volume) ∧
      (∀n,Integrable (fun t↦∫x,H t x*fn n t x) ((volume:Measure ℝ).restrict (Icc 0 1))) ∧
      Integrable (fun t↦∫x,H t x*f t x) ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
      Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*fn n t x) atTop
        (𝓝 (∫t in Icc (0:ℝ) 1,∫x,H t x*f t x))

structure Conclusion {B:Type*} (q:ℝ) (hq:1<q) (data:B→ℕ→Plane→ℝ)
    (e:∀b n,LagrangianEulerEvolution q hq (data b n)) (ν:B→Plane→ℝ) (M:ℝ) where
  index : ℕ→ℕ
  strictMono : StrictMono index
  limit : ∀b,LagrangianEulerEvolution q hq (ν b)
  evolution_conclusions : ∀b,Theorem12EvolutionConclusions (limit b)
  strong_one : ∀b,UniformStrongLpConvergence (fun n↦(e b (index n)).vorticity)
    (limit b).vorticity 1 le_rfl volume
  strong_q : ∀b,UniformStrongLpConvergence (fun n↦(e b (index n)).vorticity)
    (limit b).vorticity (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) volume
  strong_velocity : ∀b,UniformStrongLocalL2Convergence (fun n↦(e b (index n)).velocity) (limit b).velocity
  inverse_convergence : ∀b,UniformLocalInverseConvergence (fun n↦(e b (index n)).inverseFlow) (limit b).inverseFlow
  weak_star : ∀b,WeakStarPairings hq (fun n↦(e b (index n)).vorticity) (limit b).vorticity
  initial_norm_bound : ∀b,(eLpNorm (ν b) 1 volume).toReal+(eLpNorm (ν b) (ENNReal.ofReal q) volume).toReal≤M
  vorticity_bound : ∀b t,t∈Icc (0:ℝ) 1 → MemLp ((limit b).vorticity t) (ENNReal.ofReal q) volume ∧
    (eLpNorm ((limit b).vorticity t) (ENNReal.ofReal q) volume).toReal≤M
  velocity_memLp_top : ∀b,MemLp (Function.uncurry (limit b).velocity) ⊤ WeakEquation.spacetimeVolume
  speed_bound : ∀b,∀ᵐ p ∂WeakEquation.spacetimeVolume,‖(limit b).velocity p.1 p.2‖≤canonicalVelocityBoundConstant q*M
  initial_velocity : ∀b,∀ᵐ x ∂volume,Integrable (fun y↦ν b y • kernel (x-y)) volume ∧
    (limit b).velocity 0 x=∫y,ν b y • kernel (x-y)
  divergence_free : ∀b,WeakEquation.IsWeaklyDivergenceFree (limit b).velocity
  jacobian : B→ℝ→Plane→(Plane→L[ℝ]Plane)
  jacobian_measurable : ∀b,StronglyMeasurable (Function.uncurry (jacobian b))
  jacobian_bound : ∀b t,t∈Icc (0:ℝ) 1 →
    CanonicalWeakGradient.IsWeakJacobian ((limit b).velocity t) (jacobian b t) ∧
      MemLp (jacobian b t) (ENNReal.ofReal q) volume ∧
      (eLpNorm (jacobian b t) (ENNReal.ofReal q) volume).toReal≤RieszLpBounds.largeQConstant*q*M
  jacobian_cost_integrable : ∀b,Integrable (fun t↦(eLpNorm (jacobian b t) (ENNReal.ofReal q) volume).toReal)
    (volume.restrict (Icc (0:ℝ) 1))
  jacobian_cost_bound : ∀b,(∫t in Icc (0:ℝ) 1,(eLpNorm (jacobian b t) (ENNReal.ofReal q) volume).toReal)≤
    RieszLpBounds.largeQConstant*q*M

theorem initial_norm_bound {data:ℕ→Plane→ℝ} {ν:Plane→ℝ} {q M:ℝ} {hq:1≤ENNReal.ofReal q}
    (h1:InitialLpConvergence data ν 1 le_rfl)
    (hqq:InitialLpConvergence data ν (ENNReal.ofReal q) hq)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M) :
    (eLpNorm ν 1 volume).toReal+(eLpNorm ν (ENNReal.ofReal q) volume).toReal≤M := by
  have :Fact (1≤ENNReal.ofReal q):=⟨hq⟩
  have ht:=h1.tendsto.norm.add hqq.tendsto.norm
  simp only [Lp.norm_toLp] at ht
  exact le_of_tendsto' ht hM

theorem exists_limit {B:Type*} [Countable B] {q:ℝ} {hq₁:1<q} (hq:3≤q)
    (data:B→ℕ→Plane→ℝ) (e:∀b n,LagrangianEulerEvolution q hq₁ (data b n))
    (hTop:∀b n,MemLp (data b n) ⊤ volume) {R M:ℝ}
    (hsupport:∀b n,tsupport (data b n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀b n,(eLpNorm (data b n) 1 volume).toReal+(eLpNorm (data b n) (ENNReal.ofReal q) volume).toReal≤M)
    (ν:B→Plane→ℝ) (hInit1:∀b,InitialLpConvergence (data b) (ν b) 1 le_rfl)
    (hInitq:∀b,InitialLpConvergence (data b) (ν b) (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁)) :
    Nonempty (Conclusion q hq₁ data e ν M) := by
  have h1 (b:B) (n:ℕ):=(hInit1 b).sequence_memLp n
  have hs (b:B) (n:ℕ) (x:Plane) (hx:x∉Metric.closedBall (0:Plane) R):data b n x=0:=
    image_eq_zero_of_notMem_tsupport (fun hh↦hx (hsupport b n hh))
  obtain ⟨X,hX,P,hP,hω,hu,hF,hY⟩:=BoundedEvolutionFactory.exists_family
    (fun i:B×ℕ↦e i.1 i.2) (fun i↦h1 i.1 i.2) (fun i↦hTop i.1 i.2) (fun i↦hsupport i.1 i.2)
  let Xb:=fun b n↦X (b,n)
  have hXb:=fun b n↦hX (b,n)
  obtain ⟨σ,hσ,limit,hprops,hStrong,hInv,hU,hconv⟩:=FiniteEulerLimitEvolution.exists_common_limit
    hq data h1 hTop hs Xb hXb hM ν hInit1 hInitq
  have hL1 (b:B):UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity)
      (limit b).vorticity 1 le_rfl volume:=
    (hStrong b).1.congr_sequence (fun n t ht↦(hω (b,σ n) t ht).symm)
  have hLq (b:B):UniformStrongLpConvergence (fun n↦(e b (σ n)).vorticity)
      (limit b).vorticity (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume:=
    (hStrong b).2.congr_sequence (fun n t ht↦(hω (b,σ n) t ht).symm)
  have hVel (b:B):UniformStrongLocalL2Convergence (fun n↦(e b (σ n)).velocity) (limit b).velocity:=
    (Proposition61.uniform_velocity (fun n↦h1 b (σ n)) (fun n↦hTop b (σ n))
      (fun n↦hs b (σ n)) (fun n↦hXb b (σ n)) (hU b) (hconv b)).congr_sequence
      (fun n t ht↦(hu (b,σ n) t ht).symm)
  have hInverse (b:B):UniformLocalInverseConvergence (fun n↦(e b (σ n)).inverseFlow) (limit b).inverseFlow:=
    (hInv b).congr_ae (fun n t ht↦(hY (b,σ n) t ht).symm) (fun _ _↦EventuallyEq.rfl)
  have hνM (b:B):=(initial_norm_bound (hInit1 b) (hInitq b) (hM b))
  have hνqM (b:B):(eLpNorm (ν b) (ENNReal.ofReal q) volume).toReal≤M:=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hνM b)
  choose J hJm hJprop hJI hJB using fun b↦EvolutionWeakJacobian.exists_joint_jacobian hq (limit b)
  have hcoef:0≤RieszLpBounds.largeQConstant*q:=mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)
  refine ⟨{
    index := σ
    strictMono := hσ
    limit := limit
    evolution_conclusions := hprops
    strong_one := hL1
    strong_q := hLq
    strong_velocity := hVel
    inverse_convergence := hInverse
    weak_star := EvolutionWeakStarConvergence.vorticity_pairing hq₁ e limit hLq
    initial_norm_bound := hνM
    vorticity_bound := ?_
    velocity_memLp_top := ?_
    speed_bound := ?_
    initial_velocity := ?_
    divergence_free := fun b ↦ (limit b).weakEuler.2
    jacobian := J
    jacobian_measurable := hJm
    jacobian_bound := ?_
    jacobian_cost_integrable := hJI
    jacobian_cost_bound := ?_ }⟩
  · intro b t ht
    refine ⟨(limit b).vorticity_lp.memLp t ht,?_⟩
    rw [Invariants.eLpNorm_at_every_time (limit b).regularLagrangianFlow (limit b).exactTransport
      (hInit1 b).limit_memLp.aestronglyMeasurable (ENNReal.ofReal q) t ht]
    exact hνqM b
  · exact fun b↦(EvolutionWeakJacobian.bounded_velocity hq (limit b)).1
  · intro b
    filter_upwards [(EvolutionWeakJacobian.bounded_velocity hq (limit b)).2] with p hp
    exact hp.trans (mul_le_mul_of_nonneg_left (hνM b) (canonicalVelocityBoundConstant_pos q).le)
  · exact fun b↦initial_canonical_velocity (limit b).canonical (limit b).initialVorticity
  · intro b t ht
    refine ⟨(hJprop b t ht).2.1,(hJprop b t ht).2.2.1,?_⟩
    exact (hJprop b t ht).2.2.2.trans (mul_le_mul_of_nonneg_left (hνqM b) hcoef)
  · exact fun b↦(hJB b).trans (mul_le_mul_of_nonneg_left (hνqM b) hcoef)

end EulerLean.Euler.SourceVelocityCompactness
