import EulerLean.Foundation.PlaneMeasure
import EulerLean.Imported.LeanPDE.IntegralMinkowski
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Genuine spatial L1-kernel averaging on spacetime L2 vorticity classes

Source PDF65, preparation for identifying the actual weak canonical limit.
Spatial translation preserves the ACTUAL product time/plane measure. An
actual strongly measurable vector kernel in L1 and an actual scalar L2
spacetime class supply a genuine joint averaging integrand. Its translated
section norms yield a finite integrated L2 seminorm bound. The previously
audited retained integral Minkowski theorem then proves actual integrable
rows a.e. BEFORE the genuine L2 output and raw Young bound are assembled.

No averaging integrability, Young estimate or canonical-limit identity is
assumed. Time is an arbitrary sigma-finite parameter measure. This applies
to a genuinely truncated physical kernel; the full whole-plane K is NOT
asserted globally L1, and original Euler velocity is NOT asserted globally
L2. Identification on actual finite observation/source balls, adjoint weak
pairings and the canonical weak Euler limit remain separate obligations.
No new private-library proof is copied or private module directly imported.
-/

noncomputable section
namespace EulerLean.SpacetimeSpatialConvolution
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SigmaFinite μ]

theorem translation_preserves (y : Plane) :
    MeasurePreserving (fun z : A×Plane => (z.1,z.2-y)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-y))

def convolve (k : Plane → Plane) (f : A×Plane → ℝ) (z : A×Plane) : Plane :=
  ∫ y:Plane, f (z.1,z.2-y) • k y

theorem young_bound_and_integrable {k : Plane → Plane} (hk : StronglyMeasurable k)
    (hki : Integrable k volume) (f : Lp ℝ 2 (μ.prod volume)) :
    (∀ᵐ z ∂μ.prod volume, Integrable (fun y:Plane => f (z.1,z.2-y) • k y) volume) ∧
      MemLp (convolve k (f:A×Plane → ℝ)) 2 (μ.prod volume) ∧
      eLpNorm (convolve k (f:A×Plane → ℝ)) 2 (μ.prod volume)≤
        eLpNorm k 1 volume*eLpNorm f 2 (μ.prod volume) := by
  let F : (A×Plane)×Plane → Plane := fun z => f (z.1.1,z.1.2-z.2) • k z.2
  have hFm : StronglyMeasurable F :=
    ((Lp.stronglyMeasurable f).comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).smul
      (hk.comp_measurable measurable_snd)
  have hsection (y : Plane) :
      eLpNorm (fun z:A×Plane => F (z,y)) 2 (μ.prod volume)≤‖k y‖ₑ*eLpNorm f 2 (μ.prod volume) := by
    have hp : eLpNorm (fun z:A×Plane => F (z,y)) 2 (μ.prod volume)≤
        eLpNorm (‖k y‖ • (fun z:A×Plane => f (z.1,z.2-y))) 2 (μ.prod volume) := by
      apply eLpNorm_mono
      intro z
      simp only [F,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm,le_refl]
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (norm_nonneg _),ofReal_norm] at hp
    rw [show eLpNorm (fun z:A×Plane => f (z.1,z.2-y)) 2 (μ.prod volume)=
        eLpNorm f 2 (μ.prod volume) from
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (translation_preserves y)] at hp
    exact hp
  have hsum : (∫⁻ y:Plane, eLpNorm (fun z:A×Plane => F (z,y)) 2 (μ.prod volume))≤
      eLpNorm k 1 volume*eLpNorm f 2 (μ.prod volume) := by
    apply (lintegral_mono hsection).trans_eq
    rw [lintegral_mul_const _ hk.measurable.enorm,eLpNorm_one_eq_lintegral_enorm]
  have hfin := hsum.trans_lt (ENNReal.mul_lt_top
    (memLp_one_iff_integrable.mpr hki).eLpNorm_lt_top (Lp.eLpNorm_lt_top f))
  have hInt := ae_integrable_of_lintegral_eLpNorm_lt_top
    (μ := μ.prod (volume : Measure Plane)) (ν := volume) (by norm_num : (1:ℝ)≤2)
    hFm.aestronglyMeasurable (by simpa only [ENNReal.ofReal_ofNat] using hfin)
  have hbound := eLpNorm_integral_le_lintegral_eLpNorm
    (μ := μ.prod (volume : Measure Plane)) (ν := volume) (by norm_num : (1:ℝ)≤2)
    hFm.aestronglyMeasurable
  have hm : AEStronglyMeasurable (convolve k (f:A×Plane → ℝ)) (μ.prod volume) :=
    hFm.aestronglyMeasurable.integral_prod_right'
  have hb : eLpNorm (convolve k (f:A×Plane → ℝ)) 2 (μ.prod volume)≤
      ∫⁻ y:Plane,eLpNorm (fun z:A×Plane => F (z,y)) 2 (μ.prod volume) := by
    unfold EulerLean.SpacetimeSpatialConvolution.convolve
    simpa only [F,ENNReal.ofReal_ofNat] using hbound
  exact ⟨hInt,⟨hm,hb.trans_lt hfin⟩,hb.trans hsum⟩

end EulerLean.SpacetimeSpatialConvolution
