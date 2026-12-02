import EulerLean.Euler.FiniteEulerLimitEvolution
import EulerLean.Euler.BoundedEvolutionFactory
import EulerLean.Euler.CompactnessEvolutionTransfer
import EulerLean.Euler.FixedObservableLimit

/-!
# The exact Section6.1 two-branch compactness criterion

Source PDF63–67, Proposition6.1 with q=max(p,3). The final theorem proves
THE EXISTING Proposition61Target: arbitrary finite bounded Lagrangian
Euler evolutions on the original data and their SAME fixed smooth test,
positive lower time and signed gap. No limiting flow, weak PDE, compactness,
canonicality, inverse convergence or desired gap is an additional input.

Actual bounded-class uniqueness identifies the ORIGINAL finite evolutions
with actual regularized constructions at EVERY time. One common extraction
then supplies actual unforced canonical limit evolutions and all strong
transport/velocity/inverse convergence. Only afterward does compactness of
the observation-time interval choose one further common subsequence.
The SAME limiting evolutions, original signed test and positive gap remain.
No equality with arbitrary stored finite pressures is assumed or needed.

This proves the source compactness criterion; it does NOT produce the
manuscript's finite instability data. Generic Lemma6.4 for arbitrary Sobolev
drifts and the explicit source weak-star export remain separate obligations.
No main nonunique pair, Definition1.1 or Theorem1.2 is asserted here.
-/

noncomputable section
namespace EulerLean.Euler.Proposition61
open Set Filter MeasureTheory Compactness CanonicalLocalTimeCompactness
open scoped ENNReal Topology

theorem uniform_velocity {R : ℝ} {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n,MemLp (w₀ n) 1 volume) (hTop : ∀ n,MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n x,x∉Metric.closedBall (0:Plane) R → w₀ n x=0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane)}
    (hX : ∀ n k,RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hconv : ∀ (r:ℝ) (hr:0<r),TendstoUniformly
      (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t:Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop) :
    UniformStrongLocalL2Convergence (fun n => BoundedEulerFlow.field (w₀ n) R (X n)) u := by
  intro r hr
  refine ⟨fun n => BoundedEulerTransport.strongLocalL2Path_field (h1 n) (hTop n) (hs n) (hX n) r hr,
    hu r hr,?_⟩
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp (hconv r hr)) ε hε] with n hn
  intro t ht
  have hh := hn (⟨t,ht⟩:Time)
  rw [dist_comm,dist_eq_norm] at hh
  exact hh

theorem compactness {q : ℝ} {hq : 1<q} {data : Branch → ℕ → Plane → ℝ}
    {e : (κ:Branch) → (n:ℕ) → LagrangianEulerEvolution q hq (data κ n)}
    {ν φ : Plane → ℝ} {t₀ γ : ℝ} {times : ℕ → ℝ}
    (h : FiniteInstabilityHypotheses q hq data e ν φ t₀ γ times) :
    CompactnessConclusion q hq data e ν φ t₀ γ times := by
  have : Countable Branch := Function.Injective.countable
    (f:=fun κ:Branch => match κ with | .quiet => false | .trig => true)
    (by intro a b hab; cases a <;> cases b <;> simp_all)
  obtain ⟨R,hR,hsupport⟩ := h.common_support
  obtain ⟨M,hM,hbound⟩ := h.initial_bounds
  have h1 (κ:Branch) (n:ℕ) := (h.initial_l1 κ).sequence_memLp n
  have hs (κ:Branch) (n:ℕ) (x:Plane) (hx:x∉Metric.closedBall (0:Plane) R) : data κ n x=0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hx (hsupport κ n hh))
  have hnorm (κ:Branch) (n:ℕ) :
      (eLpNorm (data κ n) 1 volume).toReal +
      (eLpNorm (data κ n) (ENNReal.ofReal q) volume).toReal≤M := by
    rw [← ENNReal.toReal_add (h1 κ n).eLpNorm_ne_top ((h.initial_lq κ).sequence_memLp n).eLpNorm_ne_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound κ n)).trans_eq (ENNReal.toReal_ofReal hM.le)
  obtain ⟨X,hX,P,hP,hω,hu,hF,hY⟩ := BoundedEvolutionFactory.exists_family
    (fun i:Branch×ℕ => e i.1 i.2) (fun i => h1 i.1 i.2)
    (fun i => h.bounded_data i.1 i.2) (fun i => hsupport i.1 i.2)
  let Xb := fun κ n => X (κ,n)
  have hXb := fun κ n => hX (κ,n)
  obtain ⟨σ,hσ,limit,hprops,hStrong,hInv,hU,hconv⟩ := FiniteEulerLimitEvolution.exists_common_limit
    h.q_ge_three data h1 h.bounded_data hs Xb hXb hnorm (fun _ => ν) h.initial_l1 h.initial_lq
  have hL1 (κ:Branch) : UniformStrongLpConvergence (fun n => (e κ (σ n)).vorticity)
      (limit κ).vorticity 1 le_rfl volume :=
    (hStrong κ).1.congr_sequence (fun n t ht => (hω (κ,σ n) t ht).symm)
  have hLq (κ:Branch) : UniformStrongLpConvergence (fun n => (e κ (σ n)).vorticity)
      (limit κ).vorticity (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) volume :=
    (hStrong κ).2.congr_sequence (fun n t ht => (hω (κ,σ n) t ht).symm)
  have hVel (κ:Branch) : UniformStrongLocalL2Convergence (fun n => (e κ (σ n)).velocity)
      (limit κ).velocity :=
    (uniform_velocity (fun n => h1 κ (σ n)) (fun n => h.bounded_data κ (σ n))
      (fun n => hs κ (σ n)) (fun n => hXb κ (σ n)) (hU κ) (hconv κ)).congr_sequence
      (fun n t ht => (hu (κ,σ n) t ht).symm)
  have hInverse (κ:Branch) : UniformLocalInverseConvergence (fun n => (e κ (σ n)).inverseFlow)
      (limit κ).inverseFlow :=
    (hInv κ).congr_ae (fun n t ht => (hY (κ,σ n) t ht).symm) (fun _ _ => EventuallyEq.rfl)
  obtain ⟨ψ,hψ,hsψ,t,ht,htpos,hlim,hI,hIg,hpair,hgap⟩ :=
    FixedObservableLimit.exists_gap_subsequence
      (fplus:=fun n => (e Branch.trig n).vorticity)
      (fminus:=fun n => (e Branch.quiet n).vorticity)
      h.test_smooth.continuous h.test_compact hσ
      (hL1 Branch.trig) (hL1 Branch.quiet) h.time_positive h.times_bounds (fun n => h.gap (σ n))
  refine ⟨fun n => σ (ψ n),hsψ,limit,hprops,?_,?_,?_,?_,t,ht,hlim,hIg,hgap⟩
  · exact fun κ => (hL1 κ).subsequence hψ.tendsto_atTop
  · exact fun κ => (hLq κ).subsequence hψ.tendsto_atTop
  · exact fun κ r hr => ((hVel κ) r hr).subsequence hψ.tendsto_atTop
  · exact fun κ => (hInverse κ).subsequence hψ.tendsto_atTop

theorem target : Proposition61Target := by
  intro p hp
  dsimp only
  intro data e ν φ t₀ γ times h
  exact compactness h

end EulerLean.Euler.Proposition61
