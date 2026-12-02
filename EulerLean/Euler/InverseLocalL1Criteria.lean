import EulerLean.Foundation.LocalL1Completion
import EulerLean.Euler.Compactness
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Actual uniform inverse measure convergence and displacement from local L1

Source PDF66, the compactness-to-transport passage. Primary RAW Markov
controls the literal strict norm-gap set by a genuine L1 seminorm; its
finiteness is used BEFORE any real comparison. The same uniform L1-class
index controls every closed time and the literal whole-plane ball-gap set.
No inverse convergence in measure is assumed.

Actual WHOLE-sequence local L1 convergence on the integer ball cover gives
one global AE subsequence at each fixed time. A genuine common displacement
bound passes by continuity of the norm to the SAME original limit. No
limiting RLF, inverse temporal Lipschitz, inverse identity or common all-time
spatial AE convergence is asserted. Applying these generic criteria to the
actual constructed inverse classes remains the following step.
-/

noncomputable section
namespace EulerLean.Euler.InverseLocalL1Criteria
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology

theorem measure_gap_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 1 μ) {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hb : (eLpNorm f 1 μ).toReal<ε*δ) :
    μ {x | ε<‖f x‖}<ENNReal.ofReal δ := by
  have hsub : {x | ε<‖f x‖} ⊆ {x | ENNReal.ofReal ε≤‖f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal ε≤‖f x‖ₑ
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx.le
  have hm := (measure_mono hsub).trans
    (meas_ge_le_lintegral_div hf.aestronglyMeasurable.enorm
      (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top)
  rw [← eLpNorm_one_eq_lintegral_enorm] at hm
  apply hm.trans_lt
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hε).ne') (Or.inl ENNReal.ofReal_ne_top)]
  rw [← ENNReal.ofReal_mul hδ.le,← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    (by simpa only [mul_comm] using hb)

theorem uniform_local_measure {F : ℕ → ℝ → Plane → Plane} {G : ℝ → Plane → Plane}
    (hFm : ∀ n (t : Icc (0:ℝ) 1),Measurable (F n t)) (hGm : ∀ (t : Icc (0:ℝ) 1),Measurable (G t))
    (hf : ∀ r n (t : Icc (0:ℝ) 1),MemLp (F n t) 1 (volume.restrict (Metric.ball (0:Plane) r)))
    (hg : ∀ r (t : Icc (0:ℝ) 1),MemLp (G t) 1 (volume.restrict (Metric.ball (0:Plane) r)))
    (hc : ∀ r,TendstoUniformly
      (fun n (t : Icc (0:ℝ) 1) => (hf r n t).toLp (F n t))
      (fun t : Icc (0:ℝ) 1 => (hg r t).toLp (G t)) atTop) :
    Compactness.UniformLocalInverseConvergence F G := by
  intro r hr ε hε δ hδ
  filter_upwards [(Metric.tendstoUniformly_iff.mp (hc r)) (ε*δ) (mul_pos hε hδ)] with n hn
  intro t ht
  have hb := hn (⟨t,ht⟩:Icc (0:ℝ) 1)
  rw [dist_comm,dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp] at hb
  have hm := measure_gap_bound ((hf r n ⟨t,ht⟩).sub (hg r ⟨t,ht⟩)) hε hδ hb
  have hs : MeasurableSet {x | ε<‖F n t x-G t x‖} :=
    measurableSet_lt measurable_const (((hFm n ⟨t,ht⟩).sub (hGm ⟨t,ht⟩)).norm)
  simp only [Pi.sub_apply] at hm
  rw [Measure.restrict_apply hs] at hm
  convert hm using 1
  congr 1
  ext x
  exact and_comm

theorem displacement_of_local_limits {F : ℕ → Plane → Plane} {G : Plane → Plane} {U : ℝ}
    (hf : ∀ k n,MemLp (F n) 1 (LocalL1Completion.ballMeasure k))
    (hg : ∀ k,MemLp G 1 (LocalL1Completion.ballMeasure k))
    (hc : ∀ k,Tendsto (fun n => (hf k n).toLp (F n)) atTop (𝓝 ((hg k).toLp G)))
    (hb : ∀ n,∀ᵐ x ∂volume,‖F n x-x‖≤U) : ∀ᵐ x ∂volume,‖G x-x‖≤U := by
  obtain ⟨φ,_hφ,hφ⟩ := LocalL1Completion.exists_subsequence hf hg hc
  filter_upwards [hφ,ae_all_iff.mpr hb] with x hx hxb
  exact le_of_tendsto ((hx.sub tendsto_const_nhds).norm)
    (Eventually.of_forall fun n => hxb (φ n))

end EulerLean.Euler.InverseLocalL1Criteria
