import EulerLean.Euler.LocalMPComposition

/-!
# Local AE-field composition through genuine measure-preserving maps

This adapter preserves the frozen measurable-field analytic core. The actual
local Integrable field supplies its genuine strongly measurable representative.
A product-measure AE equality is zero-extended first, then pulled back by the
TRUE measurable skew MP map; the actual joint tube guard identifies the
original local fields on the finite label ball. No per-time-to-joint shortcut,
pointwise representative agreement, or field measurability oracle is used.

Both local representative and pullback AE congruences are proved BEFORE any
composition, integrability or norm-integral identity is transferred. The fixed
and varying drift theorems therefore require ONLY actual local integrability
and actual local L1 field convergence, while retaining genuine measurable MP
maps, tube guards and pointwise map convergence as explicit analytic inputs.

Actual RLF/limit-curve applications must derive those map inputs. No desired
drift-composition limit, trajectory integral equation, limiting ODE, inverse or
rough-flow existence is assumed. Original AE field representatives are retained.
-/

noncomputable section
namespace EulerLean.Euler.AEMPComposition
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

variable {μ:Measure ℝ} [IsFiniteMeasure μ]

theorem ae_pullback {E:Type*} [Zero E] {f g:ℝ×Plane→E} {X:ℝ→Plane→Plane}
    (hXm:Measurable (Function.uncurry X))
    (hX:∀ᵐ t ∂μ,MeasurePreserving (X t) volume volume) (R S:ℝ)
    (he:f=ᵐ[μ.prod (volume.restrict (ball (0:Plane) S))] g)
    (hTube:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),X p.1 p.2∈ball (0:Plane) S) :
    (fun p:ℝ×Plane↦f (p.1,X p.1 p.2))=ᵐ[μ.prod (volume.restrict (ball (0:Plane) R))]
      (fun p↦g (p.1,X p.1 p.2)) := by
  let A:Set (ℝ×Plane) := univ×ˢball (0:Plane) S
  have hA:MeasurableSet A := MeasurableSet.univ.prod measurableSet_ball
  have he':f=ᵐ[(μ.prod volume).restrict A] g := by
    simpa only [A,← Measure.prod_restrict,Measure.restrict_univ] using he
  have hcut:A.indicator f=ᵐ[μ.prod volume] A.indicator g :=
    (ae_eq_restrict_iff_indicator_ae_eq hA).mp he'
  have hskew:MeasurePreserving (fun p:ℝ×Plane↦(p.1,X p.1 p.2)) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hXm (hX.mono fun _ ht↦ht.map_eq)
  have hp := (hskew.quasiMeasurePreserving.ae_eq_comp hcut).filter_mono
    (ae_mono (Measure.prod_mono le_rfl (Measure.restrict_le_self:volume.restrict (ball (0:Plane) R)≤volume)))
  filter_upwards [hp,hTube] with p hp ht
  have hmem:(p.1,X p.1 p.2)∈A := ⟨mem_univ _,ht⟩
  simpa only [Function.comp_apply,indicator_of_mem hmem] using hp

theorem integrable_pullback {v X:ℝ→Plane→Plane}
    (hXm:Measurable (Function.uncurry X))
    (hX:∀ᵐ t ∂μ,MeasurePreserving (X t) volume volume) (R S:ℝ)
    (hv:Integrable (Function.uncurry v) (μ.prod (volume.restrict (ball (0:Plane) S))))
    (hTube:∀ᵐ p ∂μ.prod (volume.restrict (ball (0:Plane) R)),X p.1 p.2∈ball (0:Plane) S) :
    Integrable (fun p:ℝ×Plane↦v p.1 (X p.1 p.2)) (μ.prod (volume.restrict (ball (0:Plane) R))) ∧
      (∫p:ℝ×Plane,‖v p.1 (X p.1 p.2)‖ ∂μ.prod (volume.restrict (ball (0:Plane) R)))≤
        ∫p:ℝ×Plane,‖v p.1 p.2‖ ∂μ.prod (volume.restrict (ball (0:Plane) S)) := by
  let w:ℝ→Plane→Plane := fun t x↦hv.aestronglyMeasurable.mk (Function.uncurry v) (t,x)
  have hwm:Measurable (Function.uncurry w) := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he:Function.uncurry w=ᵐ[μ.prod (volume.restrict (ball (0:Plane) S))] Function.uncurry v :=
    hv.aestronglyMeasurable.ae_eq_mk.symm
  have hwI:Integrable (Function.uncurry w) (μ.prod (volume.restrict (ball (0:Plane) S))) := hv.congr he.symm
  obtain ⟨hI,hB⟩:=LocalMPComposition.integrable_pullback hwm hXm hX R S hwI hTube
  have hp:=ae_pullback hXm hX R S he hTube
  refine ⟨hI.congr hp,?_⟩
  have heP:=integral_congr_ae (hp.fun_comp (fun z:Plane↦‖z‖))
  have heV:=integral_congr_ae (he.fun_comp (fun z:Plane↦‖z‖))
  simp only [Function.comp_def,Function.uncurry] at heP heV
  rw [heP,heV] at hB
  exact hB

theorem composition_tendsto {v:ℝ→Plane→Plane} {Xn:ℕ→ℝ→Plane→Plane} {X:ℝ→Plane→Plane}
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
  let w:ℝ→Plane→Plane := fun t x↦hv.aestronglyMeasurable.mk (Function.uncurry v) (t,x)
  have hwm:Measurable (Function.uncurry w) := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he:Function.uncurry w=ᵐ[μ.prod (volume.restrict (ball (0:Plane) S))] Function.uncurry v :=
    hv.aestronglyMeasurable.ae_eq_mk.symm
  have hwI:Integrable (Function.uncurry w) (μ.prod (volume.restrict (ball (0:Plane) S))) := hv.congr he.symm
  have hen (n:ℕ):=(ae_pullback (hXnm n) (hXn n) R S he (hTuben n)).sub (ae_pullback hXm hX R S he hTube)
  obtain ⟨hI,hlim⟩:=LocalMPComposition.composition_tendsto hwm hXnm hXm hXn hX R S hwI hTuben hTube hconv
  refine ⟨fun n↦(hI n).congr (hen n),?_⟩
  exact hlim.congr' (Eventually.of_forall (fun n↦integral_congr_ae
    ((hen n).fun_comp (fun z:Plane↦‖z‖))))

theorem varying_composition_tendsto {un:ℕ→ℝ→Plane→Plane} {v:ℝ→Plane→Plane}
    {Xn:ℕ→ℝ→Plane→Plane} {X:ℝ→Plane→Plane}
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
  have hun (n:ℕ):Integrable (Function.uncurry (un n))
      (μ.prod (volume.restrict (ball (0:Plane) S))) :=
    ((hErr n).add hv).congr (Eventually.of_forall (fun p↦sub_add_cancel _ _))
  let wn (n:ℕ):ℝ→Plane→Plane := fun t x↦(hun n).aestronglyMeasurable.mk (Function.uncurry (un n)) (t,x)
  let w:ℝ→Plane→Plane := fun t x↦hv.aestronglyMeasurable.mk (Function.uncurry v) (t,x)
  have hwnm (n:ℕ):Measurable (Function.uncurry (wn n)) := (hun n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hwm:Measurable (Function.uncurry w) := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hen (n:ℕ):Function.uncurry (wn n)=ᵐ[μ.prod (volume.restrict (ball (0:Plane) S))] Function.uncurry (un n) :=
    (hun n).aestronglyMeasurable.ae_eq_mk.symm
  have he:Function.uncurry w=ᵐ[μ.prod (volume.restrict (ball (0:Plane) S))] Function.uncurry v :=
    hv.aestronglyMeasurable.ae_eq_mk.symm
  have hwI:Integrable (Function.uncurry w) (μ.prod (volume.restrict (ball (0:Plane) S))) := hv.congr he.symm
  have hdiff (n:ℕ):=(hen n).sub he
  have hErr':∀n,Integrable (fun p:ℝ×Plane↦wn n p.1 p.2-w p.1 p.2)
      (μ.prod (volume.restrict (ball (0:Plane) S))) := fun n↦(hErr n).congr (hdiff n).symm
  have hError':Tendsto (fun n↦∫p:ℝ×Plane,‖wn n p.1 p.2-w p.1 p.2‖
      ∂μ.prod (volume.restrict (ball (0:Plane) S))) atTop (𝓝 0) :=
    hError.congr' (Eventually.of_forall (fun n↦(integral_congr_ae ((hdiff n).fun_comp (fun z:Plane↦‖z‖))).symm))
  obtain ⟨hI,hlim⟩:=LocalMPComposition.varying_composition_tendsto hwnm hwm hXnm hXm hXn hX R S
    hwI hErr' hError' hTuben hTube hconv
  have hcomp (n:ℕ):=(ae_pullback (hXnm n) (hXn n) R S (hen n) (hTuben n)).sub
    (ae_pullback hXm hX R S he hTube)
  refine ⟨fun n↦(hI n).congr (hcomp n),?_⟩
  exact hlim.congr' (Eventually.of_forall (fun n↦integral_congr_ae
    ((hcomp n).fun_comp (fun z:Plane↦‖z‖))))

end EulerLean.Euler.AEMPComposition
