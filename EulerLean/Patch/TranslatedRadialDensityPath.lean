/-
Actual physical probability patches from a continuous radial profile and
continuous centers. The density is literally eta^-2 times the original
pi^-1 radial-domain indicator evaluated at (x-center)/eta. Audited real
Haar dilation and genuine jointly continuous measure-preserving translation
transfer the SAME finite-Lp classes. Joint measurability and a uniform
finite L1/top norm bound are derived before any flow construction. Mass
is preserved by the actual Jacobians and translations.

The profile need not have unit mass for these path assertions; the final
mass theorem requires and uses its actual integral. No transport, PDE,
centroid dynamics, prescribed-class path or current norm is assumed.
-/
import EulerLean.Patch.RadialDensityPath
import EulerLean.Euler.SpatialLpScaling
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section
namespace EulerLean.Patch.TranslatedRadialDensityPath
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal

def density (η:ℝ) (c:Plane) (R:ℝ→ℝ) (x:Plane):ℝ :=
  CanonicalSpatialRescaling.density η⁻¹ 1 (RadialAreaCentroid.density R) (x-c)

theorem density_eq (η:ℝ) (c:Plane) (R:ℝ→ℝ) (x:Plane):
    density η c R x=η⁻¹^2*RadialAreaCentroid.density R (η⁻¹ • (x-c)) := by
  simp only [density,CanonicalSpatialRescaling.density,div_one]

section Parameter
variable {A:Type*} [TopologicalSpace A] {R:A→ℝ→ℝ} {c:A→Plane} {η:ℝ}
    (hη:0<η) (hR:Continuous (Function.uncurry R))

include hη hR

theorem memLp (a:A) (p:ℝ≥0∞):MemLp (density η (c a) (R a)) p volume := by
  exact (SpatialLpScaling.memLp_density (inv_pos.mpr hη) 1 (RadialDensityPath.memLp hR a p)).comp_measurePreserving
    (show MeasurePreserving (fun x:Plane=>x-c a) volume volume by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-c a))

theorem continuous_toLp [FirstCountableTopology A] (hc:Continuous c)
    {B:ℝ} (hB:∀a θ,R a θ≤B) {p:ℝ≥0∞} [Fact (1≤p)] (hp:p≠⊤):
    Continuous (fun a:A=>(memLp hη hR a p).toLp (density η (c a) (R a))) := by
  let F (a:A):Plane→ℝ:=CanonicalSpatialRescaling.density η⁻¹ 1 (RadialAreaCentroid.density (R a))
  have hF (a:A):MemLp (F a) p volume:=
    SpatialLpScaling.memLp_density (inv_pos.mpr hη) 1 (RadialDensityPath.memLp hR a p)
  have hCF:Continuous (fun a:A=>(hF a).toLp (F a)):=
    SpatialLpScaling.continuous_toLp_density (inv_pos.mpr hη) (by norm_num) Fact.out
      (fun a=>RadialDensityPath.memLp hR a p) (RadialDensityPath.continuous_toLp hR hB hp)
  let S (a:A):C(Plane,Plane):=⟨fun x=>x-c a,continuous_id.sub continuous_const⟩
  have hS:Continuous S := by
    exact (⟨fun z:A×Plane=>z.2-c z.1,continuous_snd.sub (hc.comp continuous_fst)⟩:C(A×Plane,Plane)).curry.continuous
  have hMP (a:A):MeasurePreserving (S a) volume volume := by
    simpa only [S,ContinuousMap.coe_mk,sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-c a)
  exact hCF.compMeasurePreservingLp hS hMP hp

omit hη in
theorem measurable_joint [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (hc:Continuous c):Measurable (fun p:A×Plane=>density η (c p.1) (R p.1) p.2) := by
  have hm:Measurable (fun p:A×Plane=>(p.1,η⁻¹ • (p.2-c p.1))) :=
    measurable_fst.prodMk ((measurable_snd.sub (hc.measurable.comp measurable_fst)).const_smul η⁻¹)
  have hh := (RadialDensityPath.measurable_joint hR).comp hm
  simpa only [density_eq,Function.comp_def] using hh.const_mul (η⁻¹^2)

theorem integral_density (a:A):
    (∫x:Plane,density η (c a) (R a) x)=∫y:Plane,RadialAreaCentroid.density (R a) y := by
  have hμ:=RadialDensityPath.memLp hR a 1
  have hD:=CanonicalSpatialRescaling.integral_density (inv_pos.mpr hη) 1 (memLp_one_iff_integrable.mp hμ)
  change (∫x:Plane,CanonicalSpatialRescaling.density η⁻¹ 1 (RadialAreaCentroid.density (R a)) (x-c a))=_
  calc
    _ = ∫x:Plane,CanonicalSpatialRescaling.density η⁻¹ 1 (RadialAreaCentroid.density (R a)) x:=by
      exact integral_sub_right_eq_self _ (c a)
    _ = _:=by simpa only [inv_one,one_mul] using hD.2

theorem norm_bounds {B:ℝ} (hB:∀a θ,R a θ≤B) (a:A):
    (eLpNorm (density η (c a) (R a)) 1 volume).toReal+
      (eLpNorm (density η (c a) (R a)) ⊤ volume).toReal≤
      (1+η⁻¹^2)*(Real.pi⁻¹*((volume:Measure Plane) (Metric.closedBall 0 B)).toReal+Real.pi⁻¹) := by
  have hNorm (p:ℝ≥0∞):eLpNorm (density η (c a) (R a)) p volume=
      ENNReal.ofReal (SpatialLpScaling.normFactor η⁻¹ 1 p)*eLpNorm (RadialAreaCentroid.density (R a)) p volume := by
    have hMP:MeasurePreserving (fun x:Plane=>x-c a) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-c a)
    have hF:=SpatialLpScaling.memLp_density (inv_pos.mpr hη) 1 (RadialDensityPath.memLp hR a p)
    change eLpNorm (fun x=>CanonicalSpatialRescaling.density η⁻¹ 1 (RadialAreaCentroid.density (R a)) (x-c a)) p volume=_
    calc
      _ = eLpNorm (CanonicalSpatialRescaling.density η⁻¹ 1 (RadialAreaCentroid.density (R a))) p volume:=by
        exact eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hMP
      _ = _:=SpatialLpScaling.eLpNorm_density (inv_pos.mpr hη) (by norm_num) (RadialDensityPath.memLp hR a p)
  rw [hNorm 1,hNorm ⊤,SpatialLpScaling.normFactor_one (inv_pos.mpr hη),
    SpatialLpScaling.normFactor_top,inv_one,div_one,ENNReal.ofReal_one,one_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  have hh:=RadialDensityPath.norm_bounds hB a
  have h1:0≤(eLpNorm (RadialAreaCentroid.density (R a)) 1 volume).toReal:=ENNReal.toReal_nonneg
  have hT:0≤(eLpNorm (RadialAreaCentroid.density (R a)) ⊤ volume).toReal:=ENNReal.toReal_nonneg
  nlinarith [sq_nonneg η⁻¹]
end Parameter
end EulerLean.Patch.TranslatedRadialDensityPath
