import EulerLean.Euler.FiniteEulerStrongTransport
import EulerLean.Euler.FiniteEulerRegularFlow
import EulerLean.Euler.StrongTransportCanonicalIdentification
import EulerLean.Euler.StrongTransportWeakVorticityIdentification
import EulerLean.Euler.CanonicalWeakEulerLimit
import EulerLean.Euler.EvolutionConsequences

/-!
# Actual canonical Lagrangian Euler limits of the finite Euler family

Source PDF65–67, the compactness, inverse-flow and strong-transport assembly.
The fixed-fields helper preserves the supplied SAME velocity and pressure.
The common-family theorem DISCHARGES that helper's weak Euler premise by
invoking the actual common finite Euler compactness construction ONCE.
Its ONE strict subsequence is chosen before ALL countable branches, real
observation balls and times; no limiting PDE, inverse law, flow equation,
strong transport convergence or canonical identification is supplied.

Strong initial L1/Lq convergence and the finite-data common carrier/norm
bounds are explicit source analytic hypotheses. The output consists of
actual unforced canonical evolutions with strong transported vorticity,
exact AE invertible MP transport, actual inverse convergence in measure,
and all derived evolution conclusions.
The manuscript data construction, generic Sobolev-drift Lemma6.4, explicit
weak-star export, prescribed p with q=max(p,3), and the two-branch SAME-test
signed gap remain separate. This does not prove Definition1.1/Theorem1.2.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerLimitEvolution
open Set Filter MeasureTheory CanonicalLocalTimeCompactness Compactness
open FiniteEulerStrongTransport
open scoped ENNReal Topology

theorem initial_subsequence {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {p : ℝ≥0∞} {hp : 1≤p}
    (h : InitialLpConvergence f g p hp) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    InitialLpConvergence (fun n => f (σ n)) g p hp := by
  have : Fact (1≤p) := ⟨hp⟩
  exact ⟨fun n => h.sequence_memLp (σ n),h.limit_memLp,h.tendsto.comp hσ.tendsto_atTop⟩

theorem exists_fixed_fields {q M R : ℝ} (hq : 3≤q) {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n,MemLp (w₀ n) 1 volume) (hTop : ∀ n,MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n x,x∉Metric.closedBall (0:Plane) R → w₀ n x=0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane)}
    (hX : ∀ n k,RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n,(eLpNorm (w₀ n) 1 volume).toReal+
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M)
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hconv : ∀ (r:ℝ) (hr:0<r),TendstoUniformly
      (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t:Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {ν : Plane → ℝ} (hInit1 : InitialLpConvergence w₀ ν 1 le_rfl)
    (hInitq : InitialLpConvergence w₀ ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)))
    {P : ℝ → Plane → ℝ} (hP : WeakEquation.IsWeakEuler u P) :
    ∃ e : LagrangianEulerEvolution q (one_lt_of_three_le hq) ν,
      e.velocity=u ∧ e.pressure=P ∧
      UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
        e.vorticity 1 le_rfl volume ∧
      UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
        e.vorticity (ENNReal.ofReal q) (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume ∧
      UniformLocalInverseConvergence (fun n => BoundedEulerFlow.inverse (w₀ n) R (X n))
        e.inverseFlow := by
  obtain ⟨Y,hYm,hYMP,hY,hn,hcY,hω1,hωq⟩ := exists_strong_transport hq h1 hTop hs hX hM hu hum hconv hInit1 hInitq
  obtain ⟨F,hFm,hFlow,hdisp⟩ := FiniteEulerRegularFlow.exists_regularFlow
    hq h1 hTop hs hX hM hYm hY hn hcY hu hum hconv
  let Ω : ℝ → Plane → ℝ := fun t => ν ∘ Y t
  have hΩm := StrongTransportWeakVorticityIdentification.aestronglyMeasurable_inverse_composition
    hInit1.limit_memLp.aestronglyMeasurable hYm (fun t ht => hYMP ⟨t,ht⟩)
  have hEq := StrongTransportCanonicalIdentification.canonical_ae_every_time
    h1 hTop hs hX hu hconv (by linarith : 2<q) hω1 hωq
  have hCanon : IsCanonicalVelocity Ω u := by
    intro t ht
    filter_upwards [hEq t ht] with x hx
    exact ⟨integrable_vorticity_smul_kernel_of_two_lt (by linarith : 2<q)
      (hω1.limit_path.memLp t ht) (hωq.limit_path.memLp t ht) x,hx⟩
  have hTrans : Flow.ExactTransport Ω ν F :=
    (Flow.exactTransport_iff_eulerian hFlow.inverse_at).mpr
      (fun _ _ => Eventually.of_forall fun _ => rfl)
  have hInitial : Ω 0 =ᵐ[volume] ν := by
    filter_upwards [(hFlow.inverse_at 0 ⟨le_rfl,zero_le_one⟩).left_inverse_ae,
      hFlow.trajectories] with x hx hxt
    have hy : Y 0 x=x := by simpa only [hxt.2.1] using hx
    exact congrArg ν hy
  let e : LagrangianEulerEvolution q (one_lt_of_three_le hq) ν :=
    {vorticity:=Ω,velocity:=u,pressure:=P,flow:=F,inverseFlow:=Y,
     vorticity_measurable:=hΩm,velocity_measurable:=hum.aestronglyMeasurable,
     vorticity_l1:=hω1.limit_path,vorticity_lp:=hωq.limit_path,canonical:=hCanon,
     regularLagrangianFlow:=hFlow,exactTransport:=hTrans,initialVorticity:=hInitial,weakEuler:=hP}
  exact ⟨e,rfl,rfl,hω1,hωq,inverse_uniform_measure h1 hTop hs hX hYm hY hn hcY⟩

theorem exists_common_limit {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n,MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n,MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n x,x∉Metric.closedBall (0:Plane) R → w₀ b n x=0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane))
    (hX : ∀ b n k,RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n,(eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M)
    (ν : B → Plane → ℝ) (hInit1 : ∀ b,InitialLpConvergence (w₀ b) (ν b) 1 le_rfl)
    (hInitq : ∀ b,InitialLpConvergence (w₀ b) (ν b) (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_of_three_le hq))) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧
      ∃ e : ∀ b,LagrangianEulerEvolution q (one_lt_of_three_le hq) (ν b),
        (∀ b,Theorem12EvolutionConclusions (e b)) ∧
        (∀ b,UniformStrongLpConvergence
          (fun n => BoundedEulerTransport.vorticity (w₀ b (σ n)) R (X b (σ n)))
          (e b).vorticity 1 le_rfl volume ∧
          UniformStrongLpConvergence
          (fun n => BoundedEulerTransport.vorticity (w₀ b (σ n)) R (X b (σ n)))
          (e b).vorticity (ENNReal.ofReal q)
          (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume) ∧
        (∀ b,UniformLocalInverseConvergence
          (fun n => BoundedEulerFlow.inverse (w₀ b (σ n)) R (X b (σ n))) (e b).inverseFlow) ∧
        ∃ hu : ∀ b,StrongLocalL2Path (e b).velocity,
          ∀ b (r:ℝ) (hr:0<r),TendstoUniformly
            (fun n t => fieldClass (h1 b (σ n)) (hTop b (σ n)) (hs b (σ n))
              (hX b (σ n)) r hr t)
            (fun t:Time => ((hu b r hr).memLp t t.2).toLp ((e b).velocity t)) atTop := by
  obtain ⟨P,hP,hP3,u,hum,hS,w,Q,σ,hσ,hB,hconv,hw,hQ,he,hcanon⟩ :=
    CanonicalWeakEulerLimit.exists_common_canonical_weakEuler hq w₀ h1 hTop hs X hX hM
  have hEach (b:B) := exists_fixed_fields hq (fun n => h1 b (σ n))
    (fun n => hTop b (σ n)) (fun n => hs b (σ n))
    (fun n => hX b (σ n)) (fun n => hM b (σ n)) (hS b) (hum b) (hconv b)
    (initial_subsequence (hInit1 b) hσ) (initial_subsequence (hInitq b) hσ) (he b)
  choose e hevel hepressure hStrong1 hStrongq hInv using hEach
  have hu : ∀ b,StrongLocalL2Path (e b).velocity := fun b => hevel b ▸ hS b
  refine ⟨σ,hσ,e,?_,fun b => ⟨hStrong1 b,hStrongq b⟩,hInv,hu,?_⟩
  · intro b
    exact (e b).theorem12Conclusions_of_strongLq (by linarith : 2<q) (e b).vorticity_lp
  · intro b r hr
    simpa only [hevel b] using hconv b r hr

end EulerLean.Euler.FiniteEulerLimitEvolution
