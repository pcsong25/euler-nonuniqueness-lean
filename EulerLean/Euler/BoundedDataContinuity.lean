import EulerLean.Euler.SourceVelocityCompactness
import EulerLean.Euler.UniformCanonicalTopConvergence

/-!
# Whole-sequence continuous dependence at an actual bounded compact datum

Source PDF67–68, the first analytic step of Corollary6.6. The ORIGINAL
finite bounded Euler evolutions have a common initial carrier and L1/Lq
bound, q>=3, and genuine strong initial L1/Lq convergence to a bounded
compact datum nu. An actual target evolution from that SAME nu is given.
No limiting flow, strong time convergence, selected pressure identity,
compactness or continuity certificate is an additional input.

For EVERY reindexing tending to infinity, the actual source compactness
construction supplies a genuine sublimit. Bounded-data class uniqueness
identifies its vorticity with the target at EVERY physical time. The PRIMARY
subsubsequence criterion, applied to genuine continuous quotient paths,
then proves WHOLE-sequence C_tL1 and C_tLq convergence. The proved canonical
estimate gives C_tL-infinity convergence of the SAME original velocities.
No uniform finite-vorticity-infinity bound is used; the target datum is
explicitly bounded and compact, as for the fixed finite disk family.

The small generic reindexing, representative-congruence and convergence
lemmas are fully proved and DISCHARGED in whole_sequence; none is a final
compactness oracle. This is the analytic norm-continuity ingredient only.
Actual center-parameter disk data, uniform classical flow convergence,
Hausdorff supports, tagged moments and transverse crossing continuity
remain separate source6.6 obligations; no full named corollary is asserted.
-/

noncomputable section
namespace EulerLean.Euler.BoundedDataContinuity
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology BoundedContinuousFunction

lemma congr_limit {E:Type*} [NormedAddCommGroup E] {fn:ℕ→ℝ→Plane→E} {f g:ℝ→Plane→E}
    {p:ℝ≥0∞} {hp:1≤p} {μ:Measure Plane}
    (h:UniformStrongLpConvergence fn f p hp μ)
    (he:∀t,t∈Icc (0:ℝ) 1 → f t=ᵐ[μ]g t) :UniformStrongLpConvergence fn g p hp μ := by
  have :Fact (1≤p):=⟨hp⟩
  let hg:=h.limit_path.congr_ae he
  refine ⟨h.sequence_path,hg,?_⟩
  intro ε hε
  filter_upwards [h.uniform ε hε] with n hn
  intro t ht
  have hEq:(h.limit_path.memLp t ht).toLp (f t)=(hg.memLp t ht).toLp (g t):=
    MemLp.toLp_congr _ _ (he t ht)
  rw [←hEq]
  exact hn t ht

lemma uniform_of_subsequence {E:Type*} [NormedAddCommGroup E]
    {fn:ℕ→ℝ→Plane→E} {f:ℝ→Plane→E} {p:ℝ≥0∞} {hp:1≤p} {μ:Measure Plane}
    (hn:∀n,StrongLpPath (fn n) p hp μ) (hf:StrongLpPath f p hp μ)
    (hSub:∀ns:ℕ→ℕ,Tendsto ns atTop atTop → ∃ms:ℕ→ℕ,
      UniformStrongLpConvergence (fun n↦fn (ns (ms n))) f p hp μ) :
    UniformStrongLpConvergence fn f p hp μ := by
  have :Fact (1≤p):=⟨hp⟩
  let Time:=Icc (0:ℝ) 1
  let F (n:ℕ):Time→ᵇLp E p μ:=BoundedContinuousFunction.mkOfCompact
    ⟨fun t↦((hn n).memLp t t.2).toLp (fn n t),(hn n).continuous⟩
  let G:Time→ᵇLp E p μ:=BoundedContinuousFunction.mkOfCompact
    ⟨fun t↦(hf.memLp t t.2).toLp (f t),hf.continuous⟩
  have hF:Tendsto F atTop (𝓝 G):=by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms⟩:=hSub ns hns
    refine ⟨ms,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr ?_⟩
    exact hms.tendstoUniformly
  refine ⟨hn,hf,?_⟩
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hF)) ε hε] with n hnε
  intro t ht
  have hh:=hnε (⟨t,ht⟩:Time)
  simpa only [F,G,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,
    dist_eq_norm,norm_sub_rev] using hh

lemma initial_reindex {data:ℕ→Plane→ℝ} {ν:Plane→ℝ} {p:ℝ≥0∞} {hp:1≤p}
    (h:InitialLpConvergence data ν p hp) {ns:ℕ→ℕ} (hns:Tendsto ns atTop atTop) :
    InitialLpConvergence (fun n↦data (ns n)) ν p hp := by
  have :Fact (1≤p):=⟨hp⟩
  exact ⟨fun n↦h.sequence_memLp (ns n),h.limit_memLp,h.tendsto.comp hns⟩

theorem whole_sequence {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M:ℝ}
    (hsupport:∀n,tsupport (data n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:InitialLpConvergence data ν 1 le_rfl)
    (hInitq:InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁)) :
    UniformStrongLpConvergence (fun n↦(e n).vorticity) target.vorticity 1 le_rfl volume ∧
      UniformStrongLpConvergence (fun n↦(e n).vorticity) target.vorticity
        (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume ∧
      UniformStrongLpConvergence (fun n↦(e n).velocity) target.velocity ⊤ le_top volume := by
  have hSub (ns:ℕ→ℕ) (hns:Tendsto ns atTop atTop):∃ms:ℕ→ℕ,
      UniformStrongLpConvergence (fun n↦(e (ns (ms n))).vorticity) target.vorticity 1 le_rfl volume ∧
      UniformStrongLpConvergence (fun n↦(e (ns (ms n))).vorticity) target.vorticity
        (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume:=by
    obtain ⟨C⟩:=SourceVelocityCompactness.exists_limit (B:=Unit) hq
      (fun _ n↦data (ns n)) (fun _ n↦e (ns n)) (fun _ n↦hTop (ns n))
      (fun _ n↦hsupport (ns n)) (fun _ n↦hM (ns n)) (fun _↦ν)
      (fun _↦initial_reindex hInit1 hns) (fun _↦initial_reindex hInitq hns)
    have he:=BoundedEulerClassUniqueness.uniqueness (C.limit ()) target hInit1.limit_memLp hνTop hcν
    exact ⟨C.index,congr_limit (C.strong_one ()) he.1,congr_limit (C.strong_q ()) he.1⟩
  have h1:=uniform_of_subsequence (fun n↦(e n).vorticity_l1) target.vorticity_l1
    (fun ns hns↦by obtain ⟨ms,hms⟩:=hSub ns hns; exact ⟨ms,hms.1⟩)
  have hqq:=uniform_of_subsequence (fun n↦(e n).vorticity_lp) target.vorticity_lp
    (fun ns hns↦by obtain ⟨ms,hms⟩:=hSub ns hns; exact ⟨ms,hms.2⟩)
  exact ⟨h1,hqq,UniformCanonicalTopConvergence.uniform_top (by linarith : 2<q) h1 hqq
    (fun n↦(e n).canonical) target.canonical⟩

end EulerLean.Euler.BoundedDataContinuity
