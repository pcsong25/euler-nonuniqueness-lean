import EulerLean.Foundation.MovingL1CompactIntegral
import EulerLean.Foundation.LocalLpRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A compact essential carrier and the actual strong L1 path imply continuity
of weighted integrals against jointly continuous Banach-valued tests. The
primary dominated-measure restriction and measure-preserving subtype
inclusion transport the SAME quotient classes to the compact carrier.
Genuine raw whole-plane integrability is recovered before the integral
identity and continuity. The density need not be pointwise continuous.
-/

noncomputable section
namespace EulerLean.MovingL1CarrierIntegral
open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {A E : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem continuous_weighted {K : Set Plane} (hK : IsCompact K)
    (μ : A → Plane → ℝ) (hμ : ∀ a, MemLp (μ a) 1 volume)
    (hc : Continuous (fun a => (hμ a).toLp (μ a)))
    (hs : ∀ a, ∀ᵐ y ∂(volume : Measure Plane), y ∉ K → μ a y=0)
    (F : A → Plane → E) (hF : Continuous (Function.uncurry F)) :
    (∀ a, Integrable (fun y => μ a y • F a y) volume) ∧
      Continuous (fun a => ∫ y, μ a y • F a y) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := (volume : Measure Plane).comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change (Measure.comap (Subtype.val : K → Plane) volume) univ < ⊤
    rw [comap_subtype_coe_apply hK.measurableSet,image_univ,Subtype.range_val]
    exact hK.measure_lt_top⟩
  have hp : MeasurePreserving (Subtype.val : K → Plane) ν (volume.restrict K) :=
    measurePreserving_subtype_coe hK.measurableSet
  have hm (a : A) : MemLp (fun y : K => μ a y) 1 ν :=
    ((hμ a).mono_measure Measure.restrict_le_self).comp_measurePreserving hp
  have hmc : Continuous (fun a => (hm a).toLp (fun y : K => μ a y)) := by
    have hh := ((Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : K → Plane) hp).continuous.comp
      (LocalLpRestriction.restrict Measure.restrict_le_self).continuous).comp hc
    convert hh using 1
    funext a
    change _ = Lp.compMeasurePreserving Subtype.val hp
      (LocalLpRestriction.restrict Measure.restrict_le_self ((hμ a).toLp (μ a)))
    rw [LocalLpRestriction.restrict_toLp,Lp.toLp_compMeasurePreserving]
    rfl
  have hFc : Continuous (fun p : A × K => F p.1 p.2) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hh := MovingL1CompactIntegral.continuous_weighted_of_joint
    (fun a (y : K) => μ a y) hm hmc (fun a (y : K) => F a y) hFc
  have hi (a : A) : Integrable (fun y => μ a y • F a y) volume := by
    have hk : IntegrableOn (fun y => μ a y • F a y) K volume :=
      (integrableOn_iff_comap_subtypeVal hK.measurableSet).mpr (hh.1 a)
    apply hk.integrable_of_ae_notMem_eq_zero
    filter_upwards [hs a] with y hy hn
    simp only [hy hn,zero_smul]
  have he (a : A) : (∫ y : K, μ a y • F a y ∂ν) = ∫ y, μ a y • F a y := by
    change (∫ y : K, μ a y • F a y ∂(Measure.comap Subtype.val volume)) = _
    rw [integral_subtype_comap hK.measurableSet (fun y => μ a y • F a y)]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hs a] with y hy hn
    simp only [hy hn,zero_smul]
  exact ⟨hi,hh.2.congr he⟩

end EulerLean.MovingL1CarrierIntegral
