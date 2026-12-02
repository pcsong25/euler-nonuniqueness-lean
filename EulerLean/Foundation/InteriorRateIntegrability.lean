import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# A genuine global rate budget from actual local integrability

Actual integrability on EVERY compact interior interval first derives
local integrability of the SAME rate on the open physical slab. The
PRIMARY local-integrability theorem gives its actual AE strong
measurability using a genuine countable cover, without a measurability
oracle or uncountable conull-set intersection. A true integrable norm
majorant then gives global L1; Lebesgue-null endpoints preserve it on
the original CLOSED slab.

This supplies the rate-budget prerequisite of closed scalar transport.
The actual local certificates and norm majorant must still be derived;
no moment equation, derivative, AC or PDE conclusion is assumed here.
-/

noncomputable section
namespace EulerLean.InteriorRateIntegrability
open Set Filter MeasureTheory
open scoped Topology

theorem locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {T : ℝ}
    (h : ∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a<b→
      Integrable g ((volume:Measure ℝ).restrict (Icc a b))) :
    LocallyIntegrableOn g (Ioo (0:ℝ) T) volume := by
  intro x hx
  have ha : x/2∈Ioo (0:ℝ) T := ⟨by linarith [hx.1],by linarith [hx.1,hx.2]⟩
  have hb : (x+T)/2∈Ioo (0:ℝ) T := ⟨by linarith [hx.1,hx.2],by linarith [hx.2]⟩
  refine ⟨Icc (x/2) ((x+T)/2),mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ?_ ?_),?_⟩
  · linarith [hx.1]
  · linarith [hx.2]
  · exact h _ ha _ hb (by linarith [hx.1,hx.2])

theorem integrable_of_bound {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {F : ℝ → ℝ} {T : ℝ}
    (h : ∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a<b→
      Integrable g ((volume:Measure ℝ).restrict (Icc a b)))
    (hF : Integrable F ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hBound : ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),‖g t‖≤F t) :
    Integrable g ((volume:Measure ℝ).restrict (Icc 0 T)) := by
  have hI : Integrable g ((volume:Measure ℝ).restrict (Ioo 0 T)) :=
    (hF.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).mono'
      (locallyIntegrableOn h).aestronglyMeasurable hBound
  exact (integrableOn_Icc_iff_integrableOn_Ioo
    (μ := volume) (f := g) (a := (0:ℝ)) (b := T)).mpr hI

end EulerLean.InteriorRateIntegrability
