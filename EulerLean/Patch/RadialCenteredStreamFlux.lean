/-
The actual exterior-stream contribution to radial mass/centroid tangency.
For a genuine C1 scalar stream P, the mean is its literal pi^-1-domain
velocity integral. A genuine linear stream subtracts that SAME mean.
True unit mass and all weighted/domain integrabilities precede the zero
centered domain mean. The proved C1-stream flux identities then give zero
mass and first-moment boundary flux. No stream/gradient identity, assigned
mean, tangency or PDE oracle is assumed: the field is literally J grad P.
Source-local exterior stream construction is a separate application.
-/
import EulerLean.Patch.RadialCanonicalFlux

noncomputable section
namespace EulerLean.Patch.RadialCenteredStreamFlux
open Set Filter Metric MeasureTheory Euler
open scoped Topology

def mean (R : ℝ → ℝ) (P : Plane → ℝ) : Plane :=
  ∫ y:Plane,RadialAreaCentroid.density R y • perp (gradient P y)
def velocity (R : ℝ → ℝ) (P : Plane → ℝ) (y : Plane) : Plane := perp (gradient P y)-mean R P
def stream (R : ℝ → ℝ) (P : Plane → ℝ) (y : Plane) : ℝ := P y+inner ℝ (perp (mean R P)) y
def flux (R : ℝ → ℝ) (P : Plane → ℝ) (θ : ℝ) : ℝ :=
  inner ℝ (velocity R P (RadialDomain.contour R θ)) (-perp (deriv (RadialDomain.contour R) θ))

theorem stream_properties {P : Plane → ℝ} (hP : ContDiff ℝ 1 P) (R : ℝ → ℝ) :
    ContDiff ℝ 1 (stream R P) ∧ ∀ y,perp (gradient (stream R P) y)=velocity R P y := by
  let L : Plane →L[ℝ] ℝ := innerSL ℝ (perp (mean R P))
  have hS : ContDiff ℝ 1 (stream R P) := hP.add L.contDiff
  refine ⟨hS,?_⟩
  intro y
  have hD := ((hP.differentiable (by norm_num) y).hasFDerivAt).add L.hasFDerivAt
  have hD' : HasFDerivAt (stream R P) (fderiv ℝ P y+L) y := hD
  have hG : gradient (stream R P) y=gradient P y+perp (mean R P) := by
    rw [gradient,hD'.fderiv,map_add]
    exact congrArg (fun a:Plane => gradient P y+a)
      ((InnerProductSpace.toDual ℝ Plane).symm_apply_apply (perp (mean R P)))
  rw [hG,AdaptedRadius.perp_add,perp_perp]
  rfl

theorem weighted_integrable {R : ℝ → ℝ} (hR : Continuous R) {P : Plane → ℝ} (hP : ContDiff ℝ 1 P) :
    Integrable (fun y:Plane => RadialAreaCentroid.density R y • perp (gradient P y)) volume := by
  have hG : Continuous (gradient P) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hP.continuous_fderiv (by norm_num))
  have hU : Continuous (fun y => perp (gradient P y)) := continuous_const.mul hG
  have hI := (RadialDomain.integrableOn_domain hR hU).smul Real.pi⁻¹
  have he : (fun y:Plane => RadialAreaCentroid.density R y • perp (gradient P y))=
      (RadialDomain.domain R).indicator (fun y => Real.pi⁻¹ • perp (gradient P y)) := by
    funext y
    by_cases hy:y∈RadialDomain.domain R <;> simp [RadialAreaCentroid.density,hy]
  rw [he]
  exact (integrable_indicator_iff (RadialDomain.measurableSet_domain hR)).2 hI

theorem domain_integral_zero {R : ℝ → ℝ} (hR : Continuous R) {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hMass : (∫ y:Plane,RadialAreaCentroid.density R y)=1) :
    IntegrableOn (velocity R P) (RadialDomain.domain R) volume ∧
      Integrable (fun y:Plane => RadialAreaCentroid.density R y • velocity R P y) volume ∧
      (∫ y in RadialDomain.domain R,velocity R P y)=0 := by
  have hG : Continuous (gradient P) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hP.continuous_fderiv (by norm_num))
  have hU : Continuous (velocity R P) := (continuous_const.mul hG).sub continuous_const
  have hI := RadialDomain.integrableOn_domain hR hU
  have hW := weighted_integrable hR hP
  have hC := (RadialAreaCentroid.integrable_density hR).smul_const (mean R P)
  have he (y:Plane) : RadialAreaCentroid.density R y • velocity R P y=
      RadialAreaCentroid.density R y • perp (gradient P y)-RadialAreaCentroid.density R y • mean R P := by
    rw [velocity,smul_sub]
  have hA : Integrable (fun y:Plane => RadialAreaCentroid.density R y • velocity R P y) volume := by
    exact (hW.sub hC).congr (Eventually.of_forall (fun y => (he y).symm))
  have hz : (∫ y:Plane,RadialAreaCentroid.density R y • velocity R P y)=0 := by
    simp_rw [he]
    rw [integral_sub hW hC,integral_smul_const,hMass,one_smul]
    exact sub_self _
  have hi : (fun y:Plane => RadialAreaCentroid.density R y • velocity R P y)=
      (RadialDomain.domain R).indicator (fun y => Real.pi⁻¹ • velocity R P y) := by
    funext y
    by_cases hy:y∈RadialDomain.domain R <;> simp [RadialAreaCentroid.density,hy]
  rw [hi,integral_indicator (RadialDomain.measurableSet_domain hR),integral_smul] at hz
  exact ⟨hI,hA,(smul_eq_zero.mp hz).resolve_left (inv_ne_zero Real.pi_ne_zero)⟩

theorem boundary_cancellations {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hp : ∀ θ,0<R θ) (hc : R Real.pi=R (-Real.pi)) {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hMass : (∫ y:Plane,RadialAreaCentroid.density R y)=1) :
    IntervalIntegrable (flux R P) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,flux R P θ)=0 ∧
      IntervalIntegrable (fun θ => flux R P θ • RadialDomain.contour R θ) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,flux R P θ • RadialDomain.contour R θ)=0 := by
  have hS := stream_properties hP R
  have hF := RadialStreamFlux.radial_flux_identities hS.1 hR hp hc
  have he : RadialStreamFlux.flux (stream R P) (RadialDomain.contour R)=flux R P := by
    funext θ
    rw [RadialStreamFlux.flux,hS.2]
    rfl
  rw [he] at hF
  have hz : (∫ y in RadialDomain.domain R,perp (gradient (stream R P) y))=0 := by
    simp_rw [hS.2]
    exact (domain_integral_zero hR.continuous hP hMass).2.2
  exact ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.2.trans hz⟩

def fullFlux (ε : ℝ) (R : ℝ → ℝ) (P : Plane → ℝ) (θ : ℝ) : ℝ :=
  inner ℝ (RadialCanonicalFlux.velocity ε R (RadialDomain.contour R θ)+
    perp (gradient P (RadialDomain.contour R θ))-mean R P) (-perp (deriv (RadialDomain.contour R) θ))

theorem full_boundary_cancellations (ε : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hp : ∀ θ,0<R θ) (hc : R Real.pi=R (-Real.pi)) {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hMass : (∫ y:Plane,RadialAreaCentroid.density R y)=1) :
    IntervalIntegrable (fullFlux ε R P) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,fullFlux ε R P θ)=0 ∧
      IntervalIntegrable (fun θ => fullFlux ε R P θ • RadialDomain.contour R θ) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi,fullFlux ε R P θ • RadialDomain.contour R θ)=0 := by
  have hK := RadialCanonicalFlux.boundary_cancellations ε hR hp hc
  have hE := boundary_cancellations hR hp hc hP hMass
  have he (θ : ℝ) : fullFlux ε R P θ=RadialCanonicalFlux.flux ε R θ+flux R P θ := by
    simp only [fullFlux,flux,RadialCanonicalFlux.flux,velocity,inner_add_left,inner_sub_left]
    ring
  have hev (θ : ℝ) : fullFlux ε R P θ • RadialDomain.contour R θ=
      RadialCanonicalFlux.flux ε R θ • RadialDomain.contour R θ+
        flux R P θ • RadialDomain.contour R θ := by rw [he,add_smul]
  have hI : IntervalIntegrable (fullFlux ε R P) volume (-Real.pi) Real.pi := by
    exact (hK.1.add hE.1).congr (fun θ _ => (he θ).symm)
  have hIv : IntervalIntegrable (fun θ => fullFlux ε R P θ • RadialDomain.contour R θ)
      volume (-Real.pi) Real.pi := by simpa only [hev] using hK.2.2.1.add hE.2.2.1
  refine ⟨hI,?_,hIv,?_⟩
  · simp_rw [he]
    rw [intervalIntegral.integral_add hK.1 hE.1,hK.2.1,hE.2.1,add_zero]
  · simp_rw [hev]
    rw [intervalIntegral.integral_add hK.2.2.1 hE.2.2.1,hK.2.2.2,hE.2.2.2,add_zero]

end EulerLean.Patch.RadialCenteredStreamFlux
