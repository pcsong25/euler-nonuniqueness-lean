import EulerLean.Foundation.SpacetimeSpatialConvolution
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Actual bounded real spatial convolution on spacetime L2 classes

Source PDF65, weak canonical velocity identification. The shear
((t,x),y) -> ((t,x-y),y) genuinely preserves product measure. Thus actual
quotient addition and scalar identities hold on almost every entire row,
BEFORE integral algebra. Genuine row integrability from the audited Young
bound proves real linearity; its finite raw norm bound then constructs a
bounded real linear operator with the ACTUAL convolution representative.

Primary real Riesz representation transports all weak inner pairings
through any actual bounded real linear Hilbert-space map. There is no
assumed weak continuity, adjoint pairing, integrable row or convolution
identity. The actual local canonical Euler application remains separate;
neither the full K nor the whole-plane velocity is declared globally L1/L2.
-/

noncomputable section
namespace EulerLean.SpacetimeConvolutionOperator
open Set Filter MeasureTheory Measure
open scoped ENNReal Topology
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SigmaFinite μ]

theorem shear_preserves :
    MeasurePreserving (fun z : (A×Plane)×Plane => ((z.1.1,z.1.2-z.2),z.2))
      ((μ.prod (volume : Measure Plane)).prod volume) ((μ.prod (volume : Measure Plane)).prod volume) := by
  have hs := (MeasurePreserving.id (volume : Measure Plane)).skew_product
    (g := fun y (z : A×Plane) => (z.1,z.2-y))
    (measurable_fst.comp measurable_snd |>.prodMk
      ((measurable_snd.comp measurable_snd).sub measurable_fst))
    (ae_of_all _ fun y => (SpacetimeSpatialConvolution.translation_preserves (μ := μ) y).map_eq)
  exact (measurePreserving_swap.comp hs).comp measurePreserving_swap

theorem shifted_ae {f g : A×Plane → ℝ} (h : f =ᵐ[μ.prod (volume : Measure Plane)] g) :
    ∀ᵐ z ∂μ.prod (volume : Measure Plane), ∀ᵐ y ∂(volume : Measure Plane), f (z.1,z.2-y)=g (z.1,z.2-y) := by
  have hp : ∀ᵐ z ∂(μ.prod (volume : Measure Plane)).prod (volume : Measure Plane), f z.1=g z.1 :=
    quasiMeasurePreserving_fst.ae h
  exact ae_ae_of_ae_prod ((shear_preserves (μ := μ)).quasiMeasurePreserving.ae hp)

def value {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (f : Lp ℝ 2 (μ.prod (volume : Measure Plane))) : Lp Plane 2 (μ.prod (volume : Measure Plane)) :=
  (SpacetimeSpatialConvolution.young_bound_and_integrable hk hi f).2.1.toLp
    (SpacetimeSpatialConvolution.convolve k (f:A×Plane → ℝ))

theorem coeFn_value {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (f : Lp ℝ 2 (μ.prod (volume : Measure Plane))) :
    value hk hi f =ᵐ[μ.prod (volume : Measure Plane)] SpacetimeSpatialConvolution.convolve k (f:A×Plane → ℝ) :=
  (SpacetimeSpatialConvolution.young_bound_and_integrable hk hi f).2.1.coeFn_toLp

theorem value_add {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (f g : Lp ℝ 2 (μ.prod (volume : Measure Plane))) : value hk hi (f+g)=value hk hi f+value hk hi g := by
  apply Lp.ext
  filter_upwards [coeFn_value hk hi (f+g), coeFn_value hk hi f, coeFn_value hk hi g,
    Lp.coeFn_add (value hk hi f) (value hk hi g), shifted_ae (Lp.coeFn_add f g),
    (SpacetimeSpatialConvolution.young_bound_and_integrable hk hi f).1,
    (SpacetimeSpatialConvolution.young_bound_and_integrable hk hi g).1] with z hz hf hg ha he hif hig
  rw [hz,ha,Pi.add_apply,hf,hg]
  change (∫ y:Plane, (f+g) (z.1,z.2-y) • k y) =
    (∫ y:Plane, f (z.1,z.2-y) • k y)+(∫ y:Plane, g (z.1,z.2-y) • k y)
  rw [← integral_add hif hig]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]
  exact add_smul _ _ _

theorem value_smul {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (a : ℝ) (f : Lp ℝ 2 (μ.prod (volume : Measure Plane))) : value hk hi (a • f)=a • value hk hi f := by
  apply Lp.ext
  filter_upwards [coeFn_value hk hi (a • f), coeFn_value hk hi f,
    Lp.coeFn_smul a (value hk hi f), shifted_ae (Lp.coeFn_smul a f)] with z hz hf ha he
  rw [hz,ha,Pi.smul_apply,hf]
  change (∫ y:Plane, (a • f) (z.1,z.2-y) • k y) = a • (∫ y:Plane, f (z.1,z.2-y) • k y)
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]
  simpa only [Pi.smul_apply,smul_eq_mul] using (smul_smul a (f (z.1,z.2-y)) (k y)).symm

theorem value_bound {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (f : Lp ℝ 2 (μ.prod (volume : Measure Plane))) :
    ‖value hk hi f‖ ≤ (eLpNorm k 1 volume).toReal * ‖f‖ := by
  rw [value,Lp.norm_toLp]
  have hb := (SpacetimeSpatialConvolution.young_bound_and_integrable hk hi f).2.2
  have hfin : eLpNorm k 1 volume * eLpNorm f 2 (μ.prod (volume : Measure Plane)) ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hi).eLpNorm_ne_top (Lp.eLpNorm_ne_top f)
  have hh := ENNReal.toReal_mono hfin hb
  simpa only [ENNReal.toReal_mul,Lp.norm_def] using hh

def operator {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume) :
    Lp ℝ 2 (μ.prod (volume : Measure Plane)) →L[ℝ] Lp Plane 2 (μ.prod (volume : Measure Plane)) :=
  ({toFun := value hk hi, map_add' := value_add hk hi,
    map_smul' := fun a f => value_smul hk hi a f} :
    Lp ℝ 2 (μ.prod (volume : Measure Plane)) →ₗ[ℝ] Lp Plane 2 (μ.prod (volume : Measure Plane))).mkContinuous
      (eLpNorm k 1 volume).toReal (value_bound hk hi)

theorem coeFn_operator {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (f : Lp ℝ 2 (μ.prod (volume : Measure Plane))) :
    operator hk hi f =ᵐ[μ.prod (volume : Measure Plane)]
      SpacetimeSpatialConvolution.convolve k (f:A×Plane → ℝ) := coeFn_value hk hi f

theorem weak_inner_map {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : H →L[ℝ] G) {x : ℕ → H} {w : H}
    (hw : ∀ f, Tendsto (fun n => inner ℝ (x n) f) atTop (𝓝 (inner ℝ w f))) :
    ∀ g, Tendsto (fun n => inner ℝ (T (x n)) g) atTop (𝓝 (inner ℝ (T w) g)) := by
  intro g
  let ell : StrongDual ℝ H := (innerSL ℝ g).comp T
  let y := (InnerProductSpace.toDual ℝ H).symm ell
  have hrep (v : H) : ell v=inner ℝ v y := by
    have hh := congrArg (fun F : StrongDual ℝ H => F v)
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply ell)
    simpa only [InnerProductSpace.toDual_apply_apply,real_inner_comm] using hh.symm
  have he (v : H) : inner ℝ (T v) g=inner ℝ v y := by
    rw [real_inner_comm]
    exact hrep v
  simpa only [he] using hw y

end EulerLean.SpacetimeConvolutionOperator
