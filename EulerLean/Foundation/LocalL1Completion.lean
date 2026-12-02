import EulerLean.Foundation.LocalLpRestriction
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Genuine complete local L1 limits and one global a.e. subsequence

For any complete second-countable real Banach codomain, actual Cauchy classes
on every positive integer label ball have compatible WHOLE-sequence limits:
contractive restriction and uniqueness prove compatibility of the SAME sequence.
The measurable smallest-ball index glues their genuine representatives into ONE
strongly measurable global function, retaining true L1 convergence on every ball.

For any such locally converging sequence, primary extraction chooses a strict
subsequence whose L1 error on ball n is smaller than 1/(n+1). The actual indicator
of ball n times this error is a genuine GLOBAL L1 function with norm tending to
zero. Primary Lp-to-measure convergence and actual a.e. subsequence extraction
then give one global a.e. limit, since every fixed label eventually lies in the
expanding balls. No global L1 hypothesis, L0 completeness oracle, limiting flow,
pointwise limit or compatibility assumption is supplied.

For the codomain C([0,T],Plane), a.e. equality here is equality of WHOLE paths,
and convergence is in the true uniform curve norm, not merely separately at
each time. MP, inverse identities and trajectory ODE passage remain separate.
-/

noncomputable section
namespace EulerLean.LocalL1Completion
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def ballMeasure (k:ℕ) : Measure Plane := volume.restrict (ball (0:Plane) ((k:ℝ)+1))

theorem exists_ball (x:Plane) : ∃k:ℕ,‖x‖<(k:ℝ)+1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  exact ⟨k,by linarith⟩

def ballIndex (x:Plane) : ℕ := Nat.find (exists_ball x)

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem exists_limit {f:ℕ→Plane→E}
    (hf:∀ k n,MemLp (f n) 1 (ballMeasure k))
    (hc:∀ k,CauchySeq (fun n↦(hf k n).toLp (f n))) :
    ∃Z:Plane→E,StronglyMeasurable Z ∧ ∃hZ:∀k,MemLp Z 1 (ballMeasure k),
      ∀k,Tendsto (fun n↦(hf k n).toLp (f n)) atTop (𝓝 ((hZ k).toLp Z)) := by
  classical
  choose z hz using fun k↦cauchySeq_tendsto_of_complete (hc k)
  have hcomp (j k:ℕ) (hjk:j≤k) : (z k:Plane→E)=ᵐ[ballMeasure j] z j := by
    have hle : (ballMeasure j)≤ballMeasure k := Measure.restrict_mono
      (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hjk 1)) le_rfl
    exact LocalLpRestriction.limits_ae_eq hle (hf k) (hz k) (hz j)
  let Z:Plane→E := fun x↦z (ballIndex x) x
  have hm : StronglyMeasurable Z := by
    have h : Measurable Z := Measurable.find (fun k↦(Lp.stronglyMeasurable (z k)).measurable)
      (fun k↦measurableSet_lt measurable_id.norm measurable_const) exists_ball
    exact h.stronglyMeasurable
  have heq (k:ℕ) : Z=ᵐ[ballMeasure k] z k := by
    have hg : ∀ᵐ x ∂volume,∀j:ℕ,j≤k→x∈ball (0:Plane) ((j:ℝ)+1)→z j x=z k x := by
      apply ae_all_iff.mpr
      intro j
      by_cases hj:j≤k
      · have h := (ae_restrict_iff' measurableSet_ball).mp (hcomp j k hj).symm
        exact h.mono (fun x hx _↦hx)
      · exact Eventually.of_forall (fun _ hx↦False.elim (hj hx))
    filter_upwards [hg.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_ball] with x hx hxk
    have hix : x∈ball (0:Plane) ((ballIndex x:ℝ)+1) := by
      simpa only [mem_ball_zero_iff,ballIndex] using Nat.find_spec (exists_ball x)
    have hik : ballIndex x≤k := Nat.find_min' (exists_ball x)
      (by simpa only [mem_ball_zero_iff] using hxk)
    exact hx (ballIndex x) hik hix
  let hZ (k:ℕ) : MemLp Z 1 (ballMeasure k) := (Lp.memLp (z k)).ae_eq (heq k).symm
  have hclass (k:ℕ) : (hZ k).toLp Z=z k := by
    apply Lp.ext
    exact (hZ k).coeFn_toLp.trans (heq k)
  refine ⟨Z,hm,hZ,fun k↦?_⟩
  rw [hclass]
  exact hz k

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
theorem exists_subsequence {f:ℕ→Plane→E} {Z:Plane→E}
    (hf:∀ k n,MemLp (f n) 1 (ballMeasure k))
    (hZ:∀k,MemLp Z 1 (ballMeasure k))
    (ht:∀k,Tendsto (fun n↦(hf k n).toLp (f n)) atTop (𝓝 ((hZ k).toLp Z))) :
    ∃φ:ℕ→ℕ,StrictMono φ ∧ ∀ᵐ x ∂volume,Tendsto (fun n↦f (φ n) x) atTop (𝓝 (Z x)) := by
  have he (k:ℕ) : ∀ᶠ n in atTop,
      ‖(hf k n).toLp (f n)-(hZ k).toLp Z‖<1/((k:ℝ)+1) := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (ht k) _ (by positivity : 0<1/((k:ℝ)+1))
  obtain ⟨φ,hφ,hφerr⟩ := extraction_forall_of_eventually he
  let g (n:ℕ) : Plane→E := (ball (0:Plane) ((n:ℝ)+1)).indicator (f (φ n)-Z)
  have hg (n:ℕ) : MemLp (g n) 1 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr ((hf n (φ n)).sub (hZ n))
  have hgnorm (n:ℕ) : ‖(hg n).toLp (g n)‖<1/((n:ℝ)+1) := by
    have hn := hφerr n
    rw [← MemLp.toLp_sub (hf n (φ n)) (hZ n),Lp.norm_toLp] at hn
    rw [Lp.norm_toLp]
    simpa only [g,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball,ballMeasure] using hn
  have hg0 : Tendsto (fun n↦(hg n).toLp (g n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_zero_right] using squeeze_zero (fun _↦norm_nonneg _) (fun n↦(hgnorm n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ,hψ,hψlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg0).exists_seq_tendsto_ae
  have hgEq : ∀ᵐ x ∂volume,∀n,(hg n).toLp (g n) x=g n x :=
    ae_all_iff.mpr (fun n↦(hg n).coeFn_toLp)
  have hzEq : (0:Lp E 1 (volume:Measure Plane))=ᵐ[volume] (0:Plane→E) := Lp.coeFn_zero _ _ _
  refine ⟨φ∘ψ,hφ.comp hψ,?_⟩
  filter_upwards [hψlim,hgEq,hzEq] with x hx hxe hx0
  have hlim : Tendsto (fun n↦g (ψ n) x) atTop (𝓝 (0:E)) := by simpa only [hxe,hx0,Pi.zero_apply] using hx
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  have hin : ∀ᶠ n in atTop,x∈ball (0:Plane) ((ψ n:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [mem_ball_zero_iff]
    have hnk : k≤ψ n := hn.trans (hψ.id_le n)
    have hnk' : (k:ℝ)≤(ψ n:ℝ) := by exact_mod_cast hnk
    linarith
  have hEq : (fun n↦g (ψ n) x)=ᶠ[atTop] (fun n↦f (φ (ψ n)) x-Z x) := by
    filter_upwards [hin] with n hn
    simp only [g,indicator_of_mem hn,Pi.sub_apply]
  have hd := (Filter.Tendsto.congr' hEq hlim).add (tendsto_const_nhds (x:=Z x))
  simpa only [sub_add_cancel,Function.comp_apply,zero_add] using hd

end EulerLean.LocalL1Completion
