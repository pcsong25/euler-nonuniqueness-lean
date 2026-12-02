import EulerLean.Euler.FlowPathCosts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Genuine local L1 stability of drift composition through MP maps

A local spacetime L1 row is first pulled back by the actual skew MP map and
its zero extension. The actual tube guard identifies that pullback on the
finite label ball. Genuine vector tested integrability and its actual norm
integral bound are proved, with no global drift L1 assumption.

For a bounded continuous spacetime function, actual pointwise convergence of
maps gives composition convergence by primary dominated convergence on the
finite time-label measure. For an arbitrary measurable locally integrable
drift, primary L1 density supplies a genuine bounded continuous approximation;
BOTH MP pullback errors are integrable and bounded by the local approximation
error BEFORE splitting integrals. This proves actual L1 composition stability,
rather than assuming a desired drift-composition limit.

The varying-field theorem adds the true local L1 field error, pulled through
the SAME approximate MP maps, to the fixed-field composition error. All actual
tested integrabilities precede the triangle and integral limits. Joint map
measurability, MP, tube guards and pointwise map convergence are explicit
analytic inputs here; the real RLF application must derive them from actual
flows and the already constructed global common-label trajectory limit.
No trajectory FTC, limiting ODE, inverse or rough-flow existence is assumed.
-/

noncomputable section
namespace EulerLean.Euler.LocalMPComposition
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology BoundedContinuousFunction

variable {μ:Measure ℝ} [IsFiniteMeasure μ]

theorem integrable_pullback {v X:ℝ→Plane→Plane}
    (hvm:Measurable (Function.uncurry v)) (hXm:Measurable (Function.uncurry X))
    (hX:∀ᵐ t ∂μ,MeasurePreserving (X t) volume volume) (R S:ℝ)
    (hv:Integrable (Function.uncurry v) (μ.prod (volume.restrict (ball (0:Plane) S))))
    (hTube:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),X p.1 p.2∈ball (0:Plane) S) :
    Integrable (fun p:ℝ×Plane↦v p.1 (X p.1 p.2)) (μ.prod (volume.restrict (ball (0:Plane) R))) ∧
      (∫p:ℝ×Plane,‖v p.1 (X p.1 p.2)‖ ∂μ.prod (volume.restrict (ball (0:Plane) R)))≤
        ∫p:ℝ×Plane,‖v p.1 p.2‖ ∂μ.prod (volume.restrict (ball (0:Plane) S)) := by
  have hi:Integrable (Function.uncurry (fun t x↦‖v t x‖))
      (μ.prod (volume.restrict (ball (0:Plane) S))) := hv.norm
  obtain ⟨hI,_,hB⟩ := FlowPathCosts.integrable_local_error_path hXm hX R S hi hTube
  have hmeas:AEStronglyMeasurable (fun p:ℝ×Plane↦v p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R))) :=
    (hvm.comp (measurable_fst.prodMk hXm)).aestronglyMeasurable
  have hVI:Integrable (fun p:ℝ×Plane↦v p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R))) := (integrable_norm_iff hmeas).mp hI
  refine ⟨hVI,?_⟩
  rw [integral_prod (fun p:ℝ×Plane↦‖v p.1 (X p.1 p.2)‖) hVI.norm,
    integral_prod (fun p:ℝ×Plane↦‖v p.1 p.2‖) hv.norm]
  simpa only [norm_norm] using hB

theorem boundedContinuous_composition {Xn:ℕ→ℝ→Plane→Plane} {X:ℝ→Plane→Plane} (R:ℝ)
    (hXnm:∀n,Measurable (Function.uncurry (Xn n))) (hXm:Measurable (Function.uncurry X))
    (hconv:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),
      Tendsto (fun n↦Xn n p.1 p.2) atTop (𝓝 (X p.1 p.2)))
    (g:(ℝ×Plane) →ᵇ Plane) :
    (∀n,Integrable (fun p:ℝ×Plane↦g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R)))) ∧
    Tendsto (fun n↦∫p:ℝ×Plane,‖g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Plane) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm (n:ℕ) : Measurable (fun p:ℝ×Plane↦g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2)) :=
    (g.continuous.measurable.comp (measurable_fst.prodMk (hXnm n))).sub
      (g.continuous.measurable.comp (measurable_fst.prodMk hXm))
  have hb (n:ℕ) (p:ℝ×Plane) : ‖g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2)‖≤2*‖g‖ :=
    (norm_sub_le _ _).trans ((add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)).trans_eq (by ring))
  have hi (n:ℕ) : Integrable (fun p:ℝ×Plane↦g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R))) :=
    (integrable_const (2*‖g‖)).mono' (hm n).aestronglyMeasurable (Eventually.of_forall (hb n))
  refine ⟨hi,?_⟩
  have ht:Tendsto (fun n↦∫p:ℝ×Plane,‖g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R))) atTop (𝓝 (∫_:ℝ×Plane,(0:ℝ)
      ∂μ.prod (volume.restrict (ball (0:Plane) R)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _:ℝ×Plane↦2*‖g‖)
    · exact Eventually.of_forall (fun n↦(hi n).norm.aestronglyMeasurable)
    · exact Eventually.of_forall (fun n↦Eventually.of_forall (fun p↦by simpa only [norm_norm] using hb n p))
    · exact integrable_const _
    · filter_upwards [hconv] with p hp
      have hh := (g.continuous.tendsto (p.1,X p.1 p.2)).comp
        ((tendsto_const_nhds (x:=p.1)).prodMk_nhds hp)
      simpa only [Function.comp_def,sub_self,norm_zero] using
        (hh.sub (tendsto_const_nhds (x:=g (p.1,X p.1 p.2)))).norm
  simpa only [integral_zero] using ht

theorem composition_tendsto {v:ℝ→Plane→Plane} {Xn:ℕ→ℝ→Plane→Plane} {X:ℝ→Plane→Plane}
    (hvm:Measurable (Function.uncurry v))
    (hXnm:∀n,Measurable (Function.uncurry (Xn n))) (hXm:Measurable (Function.uncurry X))
    (hXn:∀n,∀ᵐ t ∂μ,MeasurePreserving (Xn n t) volume volume)
    (hX:∀ᵐ t ∂μ,MeasurePreserving (X t) volume volume) (R S:ℝ)
    (hv:Integrable (Function.uncurry v) (μ.prod (volume.restrict (ball (0:Plane) S))))
    (hTuben:∀n,∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),Xn n p.1 p.2∈ball (0:Plane) S)
    (hTube:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),X p.1 p.2∈ball (0:Plane) S)
    (hconv:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),
      Tendsto (fun n↦Xn n p.1 p.2) atTop (𝓝 (X p.1 p.2))) :
    (∀n,Integrable (fun p:ℝ×Plane↦v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R)))) ∧
    Tendsto (fun n↦∫p:ℝ×Plane,‖v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Plane) S)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hIn (n:ℕ) := (integrable_pullback hvm (hXnm n) (hXn n) R S hv (hTuben n)).1
  have hI := (integrable_pullback hvm hXm hX R S hv hTube).1
  have hDiff (n:ℕ) := (hIn n).sub hI
  refine ⟨hDiff,Metric.tendsto_nhds.mpr (fun ε hε↦?_)⟩
  obtain ⟨g,hgerr,hgI⟩ := hv.exists_boundedContinuous_integral_sub_le (by positivity : 0<ε/4)
  let E:ℝ→Plane→Plane := fun t x↦v t x-g (t,x)
  have hEm:Measurable (Function.uncurry E) := hvm.sub g.continuous.measurable
  have hEI:Integrable (Function.uncurry E) (μ.prod (volume.restrict (ball (0:Plane) S))) := hv.sub hgI
  have hEn (n:ℕ) := integrable_pullback hEm (hXnm n) (hXn n) R S hEI (hTuben n)
  have hE := integrable_pullback hEm hXm hX R S hEI hTube
  obtain ⟨hG,hGlim⟩ := boundedContinuous_composition R hXnm hXm hconv g
  have hsmall : ∀ᶠ n in atTop,(∫p:ℝ×Plane,‖g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R)))<ε/2 := hGlim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall] with n hn
  have htri (p:ℝ×Plane) : ‖v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖≤
      ‖E p.1 (Xn n p.1 p.2)‖+‖g (p.1,Xn n p.1 p.2)-g (p.1,X p.1 p.2)‖+‖E p.1 (X p.1 p.2)‖ := by
    have h := dist_triangle4 (v p.1 (Xn n p.1 p.2)) (g (p.1,Xn n p.1 p.2))
      (g (p.1,X p.1 p.2)) (v p.1 (X p.1 p.2))
    simpa only [dist_eq_norm,norm_sub_rev (g (p.1,X p.1 p.2)) (v p.1 (X p.1 p.2))] using h
  have hb := integral_mono_ae (hDiff n).norm (((hEn n).1.norm.add (hG n).norm).add hE.1.norm)
    (Eventually.of_forall htri)
  have hs1 := integral_add ((hEn n).1.norm.add (hG n).norm) hE.1.norm
  have hs2 := integral_add (hEn n).1.norm (hG n).norm
  simp only [Pi.add_apply,Pi.sub_apply] at hb hs1 hs2
  rw [hs1,hs2] at hb
  have he1 := (hEn n).2.trans hgerr
  have he2 := hE.2.trans hgerr
  have hlt : (∫p:ℝ×Plane,‖v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R)))<ε := by linarith
  have hnon : 0≤(∫p:ℝ×Plane,‖v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R))) := integral_nonneg (fun _↦norm_nonneg _)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hnon] using hlt

theorem varying_composition_tendsto {un:ℕ→ℝ→Plane→Plane} {v:ℝ→Plane→Plane}
    {Xn:ℕ→ℝ→Plane→Plane} {X:ℝ→Plane→Plane}
    (hunm:∀n,Measurable (Function.uncurry (un n))) (hvm:Measurable (Function.uncurry v))
    (hXnm:∀n,Measurable (Function.uncurry (Xn n))) (hXm:Measurable (Function.uncurry X))
    (hXn:∀n,∀ᵐ t ∂μ,MeasurePreserving (Xn n t) volume volume)
    (hX:∀ᵐ t ∂μ,MeasurePreserving (X t) volume volume) (R S:ℝ)
    (hv:Integrable (Function.uncurry v) (μ.prod (volume.restrict (ball (0:Plane) S))))
    (hErr:∀n,Integrable (fun p:ℝ×Plane↦un n p.1 p.2-v p.1 p.2)
      (μ.prod (volume.restrict (ball (0:Plane) S))))
    (hError:Tendsto (fun n↦∫p:ℝ×Plane,‖un n p.1 p.2-v p.1 p.2‖
      ∂μ.prod (volume.restrict (ball (0:Plane) S))) atTop (𝓝 0))
    (hTuben:∀n,∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),Xn n p.1 p.2∈ball (0:Plane) S)
    (hTube:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),X p.1 p.2∈ball (0:Plane) S)
    (hconv:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),
      Tendsto (fun n↦Xn n p.1 p.2) atTop (𝓝 (X p.1 p.2))) :
    (∀n,Integrable (fun p:ℝ×Plane↦un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R)))) ∧
    Tendsto (fun n↦∫p:ℝ×Plane,‖un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R))) atTop (𝓝 0) := by
  have hE (n:ℕ) := integrable_pullback (v:=fun t x↦un n t x-v t x)
    ((hunm n).sub hvm) (hXnm n) (hXn n) R S (hErr n) (hTuben n)
  obtain ⟨hV,hVlim⟩ := composition_tendsto hvm hXnm hXm hXn hX R S hv hTuben hTube hconv
  have heq (n:ℕ) (p:ℝ×Plane) :
      (un n p.1 (Xn n p.1 p.2)-v p.1 (Xn n p.1 p.2))+
      (v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2))=
      un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2) := by abel
  have hi (n:ℕ) : Integrable (fun p:ℝ×Plane↦un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0:Plane) R))) :=
    ((hE n).1.add (hV n)).congr (Eventually.of_forall (heq n))
  refine ⟨hi,?_⟩
  have hb (n:ℕ) : (∫p:ℝ×Plane,‖un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0:Plane) R)))≤
      (∫p:ℝ×Plane,‖un n p.1 p.2-v p.1 p.2‖ ∂μ.prod (volume.restrict (ball (0:Plane) S)))+
      ∫p:ℝ×Plane,‖v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖
        ∂μ.prod (volume.restrict (ball (0:Plane) R)) := by
    have htri (p:ℝ×Plane) : ‖un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖≤
        ‖un n p.1 (Xn n p.1 p.2)-v p.1 (Xn n p.1 p.2)‖+
        ‖v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)‖ := by
      simpa only [heq n p] using norm_add_le
        (un n p.1 (Xn n p.1 p.2)-v p.1 (Xn n p.1 p.2))
        (v p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2))
    have ht := integral_mono_ae (hi n).norm ((hE n).1.norm.add (hV n).norm) (Eventually.of_forall htri)
    have hs := integral_add (hE n).1.norm (hV n).norm
    simp only [Pi.add_apply] at ht hs
    rw [hs] at ht
    exact ht.trans (add_le_add (hE n).2 le_rfl)
  have ht := hError.add hVlim
  rw [zero_add] at ht
  exact squeeze_zero
    (fun n↦integral_nonneg (fun (p:ℝ×Plane)↦norm_nonneg (un n p.1 (Xn n p.1 p.2)-v p.1 (X p.1 p.2)))) hb
    ht

end EulerLean.Euler.LocalMPComposition
