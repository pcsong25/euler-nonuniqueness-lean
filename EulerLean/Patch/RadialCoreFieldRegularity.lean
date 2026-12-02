/-
Genuine qualitative regularity of the moving-core field, BEFORE transport.
The self field is the original canonical convolution of the actual signed
pi^-1 radial density. Its all-point singular rows, true L1/L3 paths and
uniform L1/top bounds are derived from the literal radial profile. The
literal probability-patch mean is continuous by the actual null-boundary
DCT, and bounded using genuine mass one.

The generic regular-field hypotheses are actual continuity, bounded speed
and a spatial Lipschitz estimate. A following application obtains these
from the original compact physical smooth stream after the continuous
center/clock substitution; no moving-frame C-infinity assertion is needed.
No core continuity/speed/Osgood, density transport or contour PDE is an input.
-/
import EulerLean.Patch.RadialPatchMeanContinuity
import EulerLean.Patch.RadialCanonicalFlux
import EulerLean.Euler.IntervalCanonicalFieldRegularity
import EulerLean.Patch.CompactExteriorExtension

noncomputable section
namespace EulerLean.Patch.RadialCoreFieldRegularity
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal

def field {A:Type*} (ε:ℝ) (R:A→ℝ→ℝ) (G:A→Plane→Plane) (a:A) (y:Plane):Plane :=
  RadialCanonicalFlux.velocity ε (R a) y+G a y-RadialPatchMeanContinuity.mean R G a

theorem properties {A:Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {R:A→ℝ→ℝ} (hR:Continuous (Function.uncurry R)) (hRhi:∀a θ,R a θ≤2)
    (hMass:∀a, (∫y:Plane,RadialAreaCentroid.density (R a) y)=1)
    {G:A→Plane→Plane} (hG:Continuous (Function.uncurry G)) {B L:ℝ}
    (hB:0≤B) (hL:0≤L) (hBound:∀a y,‖G a y‖≤B)
    (hLip:∀a x y,‖G a x-G a y‖≤L*‖x-y‖) (ε:ℝ):
    (∀a x,Integrable (fun y:Plane=>(ε*RadialAreaCentroid.density (R a) y) • kernel (x-y)) volume) ∧
    Continuous (RadialPatchMeanContinuity.mean R G) ∧
    Continuous (fun p:A×Plane=>field ε R G p.1 p.2) ∧
    ∃U≥0,∃C≥0,(∀a y,‖field ε R G a y‖≤U) ∧
      (∀a,‖RadialPatchMeanContinuity.mean R G a‖≤U) ∧
      ∀Ao:ℝ,1≤Ao→∀a x y,‖x-y‖≤Ao→
        ‖field ε R G a x-field ε R G a y‖≤C*Osgood.osgoodModulus Ao ‖x-y‖ := by
  have hRa (a:A):Continuous (R a):=hR.comp (continuous_const.prodMk continuous_id)
  have hRows (a:A) (x:Plane):=
    RadialCanonicalFlux.integrable_row ε (hRa a) x
  have h1 (a:A):MemLp (RadialAreaCentroid.density (R a)) 1 volume:=RadialDensityPath.memLp hR a 1
  have h3 (a:A):MemLp (RadialAreaCentroid.density (R a)) 3 volume:=RadialDensityPath.memLp hR a 3
  have hTop (a:A):MemLp (RadialAreaCentroid.density (R a)) ⊤ volume:=RadialDensityPath.memLp hR a ⊤
  have hc1:Continuous (fun a:A=>(h1 a).toLp (RadialAreaCentroid.density (R a))):=
    RadialDensityPath.continuous_toLp hR hRhi (by norm_num)
  let : Fact ((1:ℝ≥0∞)≤3):=⟨by norm_num⟩
  have hc3:Continuous (fun a:A=>(h3 a).toLp (RadialAreaCentroid.density (R a))):=
    RadialDensityPath.continuous_toLp hR hRhi (by norm_num)
  let M:ℝ:=Real.pi⁻¹*((volume:Measure Plane) (Metric.closedBall 0 2)).toReal+Real.pi⁻¹
  have hM0:0≤M:=by dsimp only [M];positivity
  have hM (a:A):(eLpNorm (RadialAreaCentroid.density (R a)) 1 volume).toReal+
      (eLpNorm (RadialAreaCentroid.density (R a)) ⊤ volume).toReal≤M:=
    RadialDensityPath.norm_bounds hRhi a
  let Uc:ℝ:=(2*Real.pi+1)*M
  let Cc:ℝ:=(28*Real.pi+8)*M
  have hUc:0≤Uc:=by dsimp only [Uc];positivity
  have hCc:0≤Cc:=by dsimp only [Cc];positivity
  have hCS (a:A) (y:Plane):‖canonicalVelocity (RadialAreaCentroid.density (R a)) y‖≤Uc:=
    norm_canonicalVelocity_le_uniform_one_top (h1 a) (hTop a) (hM a) y
  have hCM (Ao:ℝ) (hAo:1≤Ao) (a:A) (x y:Plane) (hxy:‖x-y‖≤Ao):
      ‖canonicalVelocity (RadialAreaCentroid.density (R a)) x-
        canonicalVelocity (RadialAreaCentroid.density (R a)) y‖≤Cc*Osgood.osgoodModulus Ao ‖x-y‖:=
    Osgood.canonicalVelocity_sub_le_osgood (h1 a) (hTop a) (hM a) hAo x y hxy
  have hLin (a:A) (y:Plane):RadialCanonicalFlux.velocity ε (R a) y=
      ε • canonicalVelocity (RadialAreaCentroid.density (R a)) y:=by
    simp only [RadialCanonicalFlux.velocity,canonicalVelocity,mul_smul,integral_smul]
  have hSelf:Continuous (fun p:A×Plane=>RadialCanonicalFlux.velocity ε (R p.1) p.2):=by
    have hh:=(IntervalCanonicalFieldRegularity.continuous_joint h1 h3 hc1 hc3 hTop).const_smul ε
    apply hh.congr
    intro p
    exact (hLin p.1 p.2).symm
  have hMean:Continuous (RadialPatchMeanContinuity.mean R G):=
    RadialPatchMeanContinuity.continuous_mean hR hRhi hB hG hBound
  have hMeanB (a:A):‖RadialPatchMeanContinuity.mean R G a‖≤B:=by
    simpa only [hMass a,mul_one] using RadialPatchMeanContinuity.norm_mean_le hR hRhi hG hBound a
  have hField:Continuous (fun p:A×Plane=>field ε R G p.1 p.2):=
    (hSelf.add hG).sub (hMean.comp continuous_fst)
  refine ⟨hRows,hMean,hField,|ε| * Uc+2*B,by positivity,|ε| * Cc+L,by positivity,?_,?_,?_⟩
  · intro a y
    have hs:‖RadialCanonicalFlux.velocity ε (R a) y‖≤|ε| * Uc:=by
      rw [hLin,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCS a y) (abs_nonneg ε)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hMeanB a)).trans
      (by nlinarith [hBound a y]))
  · intro a
    exact (hMeanB a).trans (by nlinarith [mul_nonneg (abs_nonneg ε) hUc])
  · intro Ao hAo a x y hxy
    have he:field ε R G a x-field ε R G a y=
        (RadialCanonicalFlux.velocity ε (R a) x-RadialCanonicalFlux.velocity ε (R a) y)+(G a x-G a y):=by
      dsimp only [field]
      abel
    have hs:‖RadialCanonicalFlux.velocity ε (R a) x-RadialCanonicalFlux.velocity ε (R a) y‖≤
        (|ε| * Cc)*Osgood.osgoodModulus Ao ‖x-y‖:=by
      rw [hLin,hLin,←smul_sub,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hCM Ao hAo a x y hxy) (abs_nonneg ε)).trans_eq (by ring)
    have hg:‖G a x-G a y‖≤L*Osgood.osgoodModulus Ao ‖x-y‖:=
      (hLip a x y).trans (mul_le_mul_of_nonneg_left (Osgood.le_osgoodModulus (norm_nonneg _) hxy) hL)
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hs hg).trans_eq (by ring))


def regular {A:Type*} (η:ℝ) (P:ℝ×Plane→ℝ) (clock:A→ℝ) (c:A→Plane) (a:A) (y:Plane):Plane :=
  η • StreamTestDerivatives.streamTest P (clock a,c a+η • y)

theorem compact_stream_properties {A:Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {R:A→ℝ→ℝ} (hR:Continuous (Function.uncurry R)) (hRhi:∀a θ,R a θ≤2)
    (hMass:∀a, (∫y:Plane,RadialAreaCentroid.density (R a) y)=1)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {clock:A→ℝ} {c:A→Plane} (hclock:Continuous clock) (hc:Continuous c)
    {η:ℝ} (hη:0<η) (ε:ℝ):
    Continuous (RadialPatchMeanContinuity.mean R (regular η P clock c)) ∧
    Continuous (fun p:A×Plane=>field ε R (regular η P clock c) p.1 p.2) ∧
    ∃U≥0,∃C≥0,(∀a y,‖field ε R (regular η P clock c) a y‖≤U) ∧
      (∀a,‖RadialPatchMeanContinuity.mean R (regular η P clock c) a‖≤U) ∧
      ∀Ao:ℝ,1≤Ao→∀a x y,‖x-y‖≤Ao→
        ‖field ε R (regular η P clock c) a x-field ε R (regular η P clock c) a y‖≤
          C*Osgood.osgoodModulus Ao ‖x-y‖ := by
  let V:=StreamTestDerivatives.streamTest P
  have hV:ContDiff ℝ (⊤:ℕ∞) V:=StreamTestDerivatives.contDiff_streamTest hP
  have hVS:HasCompactSupport V:=hcP.of_isClosed_subset (isClosed_tsupport V)
    (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  obtain ⟨B,hB,L,hBound,_,_,hLip⟩:=CompactExteriorExtension.global_bounds hV hVS
  have hG:Continuous (fun p:A×Plane=>regular η P clock c p.1 p.2):=by
    exact (hV.continuous.comp ((hclock.comp continuous_fst).prodMk
      ((hc.comp continuous_fst).add (continuous_snd.const_smul η)))).const_smul η
  have hGB (a:A) (y:Plane):‖regular η P clock c a y‖≤η*B:=by
    rw [regular,norm_smul,Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left (hBound _) hη.le
  have hGL (a:A) (x y:Plane):
      ‖regular η P clock c a x-regular η P clock c a y‖≤(η^2*(L:ℝ))*‖x-y‖:=by
    have hh:‖V (clock a,c a+η • x)-V (clock a,c a+η • y)‖≤(L:ℝ)*η*‖x-y‖:=by
      have he:c a+η • x-(c a+η • y)=η • (x-y):=by module
      have hs:=(hLip (clock a)).dist_le_mul (c a+η • x) (c a+η • y)
      simpa only [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hη.le,mul_assoc] using hs
    change ‖η • V (clock a,c a+η • x)-η • V (clock a,c a+η • y)‖≤_
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left hh hη.le).trans_eq (by ring)
  have hh:=properties (G:=regular η P clock c) hR hRhi hMass hG (mul_nonneg hη.le hB)
    (mul_nonneg (sq_nonneg η) L.property) hGB hGL ε
  exact hh.2

end EulerLean.Patch.RadialCoreFieldRegularity
