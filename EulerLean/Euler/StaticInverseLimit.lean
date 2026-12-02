import EulerLean.Euler.StaticMPComposition
import EulerLean.Euler.MeasurePreservingBoundedLimit
import EulerLean.Foundation.LocalL1Completion

/-!
# Actual AE inverse pairs at bounded MP map limits

Source PDF65-66. Common displacement gives genuine local integrability and
stationary finite-ball domination, so actual global AE convergence implies
local L1 convergence without requiring a global L1 map. The proved static MP
composition theorem then gives true L1 convergence of the compositions.
Every approximate composition equals the identity AE; its limiting tested
norm therefore has integral zero. The actual nonnegative integrable norm
vanishes AE, and the countable ball cover gives the whole-plane inverse law.

Limit measure preservation is derived from the proved compact-test bounded
limit theorem, before applying composition stability. Both approximate and
limiting maps retain their actual representatives. No limit inverse identity,
limit MP premise, continuity of the rough spatial maps, limiting flow, ODE,
or desired composition convergence is assumed. In the subsequent physical
application, the AE extraction may depend on the fixed physical time; no
common all-time spatial AE convergence is inferred.
-/

noncomputable section
namespace EulerLean.Euler.StaticInverseLimit
open Set Filter MeasureTheory Metric
open scoped Topology

theorem displacement_limit {fn : ℕ → Plane → Plane} {f : Plane → Plane} {C : ℝ}
    (hb : ∀ n, ∀ᵐ x ∂volume, ‖fn n x - x‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂volume, ‖f x - x‖ ≤ C := by
  filter_upwards [ae_all_iff.mpr hb, hl] with x hx hlim
  exact le_of_tendsto ((hlim.sub_const x).norm) (Eventually.of_forall hx)

theorem local_l1_convergence {fn : ℕ → Plane → Plane} {f : Plane → Plane} {C : ℝ}
    (hfn : ∀ n, Measurable (fn n)) (hf : Measurable f)
    (hb : ∀ n, ∀ᵐ x ∂volume, ‖fn n x - x‖ ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (S : ℝ) :
    Integrable f (volume.restrict (ball (0 : Plane) S)) ∧
      (∀ n, Integrable (fun x => fn n x - f x) (volume.restrict (ball (0 : Plane) S))) ∧
      Tendsto (fun n => ∫ x in ball (0 : Plane) S, ‖fn n x - f x‖) atTop (𝓝 0) := by
  have hbf := displacement_limit hb hl
  have hbound {g : Plane → Plane} (hg : ∀ᵐ x ∂volume, ‖g x - x‖ ≤ C) :
      ∀ᵐ x ∂volume.restrict (ball (0 : Plane) S), ‖g x‖ ≤ S + C := by
    filter_upwards [hg.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_ball] with x hx hxS
    have hxnorm : ‖x‖ < S := mem_ball_zero_iff.mp hxS
    calc
      ‖g x‖ = ‖(g x - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ S + C := by linarith
  have hI : Integrable (fun _ : Plane => S + C) (volume.restrict (ball (0 : Plane) S)) :=
    integrableOn_const measure_ball_ne_top
  have hfI := hI.mono' hf.aestronglyMeasurable (hbound hbf)
  have hE (n : ℕ) : ∀ᵐ x ∂volume.restrict (ball (0 : Plane) S), ‖fn n x - f x‖ ≤ 2 * (S + C) := by
    filter_upwards [hbound (hb n), hbound hbf] with x hx hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hD : Integrable (fun _ : Plane => 2 * (S + C)) (volume.restrict (ball (0 : Plane) S)) :=
    integrableOn_const measure_ball_ne_top
  have hEI (n : ℕ) : Integrable (fun x => fn n x - f x) (volume.restrict (ball (0 : Plane) S)) :=
    hD.mono' ((hfn n).sub hf).aestronglyMeasurable (hE n)
  refine ⟨hfI, hEI, ?_⟩
  have hz : ∀ᵐ x ∂volume.restrict (ball (0 : Plane) S),
      Tendsto (fun n => ‖fn n x - f x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hl.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub_const (f x)).norm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Plane => 2 * (S + C))
    (Eventually.of_forall fun n => (hEI n).norm.aestronglyMeasurable)
    (Eventually.of_forall fun n => (hE n).mono fun x hx => by simpa only [norm_norm] using hx)
    hD hz
  simpa only [integral_zero] using ht

theorem right_inverse_ae {fn gn : ℕ → Plane → Plane} {f g : Plane → Plane} {C : ℝ}
    (hC : 0 ≤ C) (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ n, MeasurePreserving (fn n) volume volume)
    (hgn : ∀ n, MeasurePreserving (gn n) volume volume)
    (hfb : ∀ n, ∀ᵐ x ∂volume, ‖fn n x - x‖ ≤ C)
    (hgb : ∀ n, ∀ᵐ x ∂volume, ‖gn n x - x‖ ≤ C)
    (hfl : ∀ᵐ x ∂volume, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hgl : ∀ᵐ x ∂volume, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (hinv : ∀ n, ∀ᵐ x ∂volume, fn n (gn n x) = x) :
    ∀ᵐ x ∂volume, f (g x) = x := by
  have hgMP := MeasurePreservingBoundedLimit.measurePreserving hC hg hgn hgb hgl
  have hbg := displacement_limit hgb hgl
  have hball (R : ℝ) : ∀ᵐ x ∂volume.restrict (ball (0 : Plane) R), f (g x) = x := by
    let S := R + C + 1
    obtain ⟨hfI, hErr, hError⟩ := local_l1_convergence (fun n => (hfn n).measurable) hf hfb hfl S
    have htube {a : Plane → Plane} (ha : ∀ᵐ x ∂volume, ‖a x - x‖ ≤ C) :
        ∀ᵐ x ∂volume.restrict (ball (0 : Plane) R), a x ∈ ball (0 : Plane) S := by
      filter_upwards [ha.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_ball] with x hx hxR
      rw [mem_ball_zero_iff] at hxR ⊢
      have he := norm_add_le (a x - x) x
      rw [sub_add_cancel] at he
      dsimp [S]
      linarith
    obtain ⟨hI, ht⟩ := StaticMPComposition.varying_composition_tendsto
      (fun n => (hfn n).measurable) hf hgn hgMP R S hfI hErr hError
      (fun n => htube (hgb n)) (htube hbg)
      (hgl.filter_mono (ae_mono Measure.restrict_le_self))
    have he (n : ℕ) : (fun x => fn n (gn n x) - f (g x)) =ᵐ[volume.restrict (ball (0 : Plane) R)]
        (fun x => x - f (g x)) :=
      (hinv n).filter_mono (ae_mono Measure.restrict_le_self) |>.mono fun x hx => by
        change fn n (gn n x) - f (g x) = x - f (g x)
        rw [hx]
    have hI' : Integrable (fun x => x - f (g x)) (volume.restrict (ball (0 : Plane) R)) :=
      (hI 0).congr (he 0)
    have hconst : Tendsto (fun _ : ℕ => ∫ x in ball (0 : Plane) R, ‖x - f (g x)‖) atTop (𝓝 0) :=
      ht.congr' (Eventually.of_forall fun n => integral_congr_ae ((he n).fun_comp (fun z : Plane => ‖z‖)))
    have hzero : (∫ x in ball (0 : Plane) R, ‖x - f (g x)‖) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => norm_nonneg (x - f (g x))) hI'.norm).mp hzero
    filter_upwards [hz] with x hx
    exact (sub_eq_zero.mp (norm_eq_zero.mp hx)).symm
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ, x ∈ ball (0 : Plane) ((k : ℝ) + 1) → f (g x) = x := by
    apply ae_all_iff.mpr
    intro k
    exact (ae_restrict_iff' measurableSet_ball).mp (hball ((k : ℝ) + 1))
  filter_upwards [hall] with x hx
  obtain ⟨k, hk⟩ := LocalL1Completion.exists_ball x
  exact hx k (mem_ball_zero_iff.mpr hk)

theorem inverse_pair {fn gn : ℕ → Plane → Plane} {f g : Plane → Plane} {C : ℝ}
    (hC : 0 ≤ C) (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ n, Flow.IsAEMeasurePreservingInverse (fn n) (gn n))
    (hfb : ∀ n, ∀ᵐ x ∂volume, ‖fn n x - x‖ ≤ C)
    (hgb : ∀ n, ∀ᵐ x ∂volume, ‖gn n x - x‖ ≤ C)
    (hfl : ∀ᵐ x ∂volume, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hgl : ∀ᵐ x ∂volume, Tendsto (fun n => gn n x) atTop (𝓝 (g x))) :
    Flow.IsAEMeasurePreservingInverse f g := by
  exact ⟨MeasurePreservingBoundedLimit.measurePreserving hC hf
    (fun n => (hfn n).measurePreserving) hfb hfl, hg,
    right_inverse_ae hC hg hf (fun n => (hfn n).inverse_measurePreserving)
      (fun n => (hfn n).measurePreserving) hgb hfb hgl hfl (fun n => (hfn n).left_inverse_ae),
    right_inverse_ae hC hf hg (fun n => (hfn n).measurePreserving)
      (fun n => (hfn n).inverse_measurePreserving) hfb hgb hfl hgl (fun n => (hfn n).right_inverse_ae)⟩

end EulerLean.Euler.StaticInverseLimit
