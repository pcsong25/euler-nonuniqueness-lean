import EulerLean.Patch.MaterialDirectionCorrection
import EulerLean.Patch.SeparatedCanonicalAllDerivatives

/-!
# Genuine finite affine material-direction correction on a neighborhood

Source PDF p.32, the algebraic prerequisite for the actual centroid
correction in (4.5). Every original signed material row for BOTH frozen
spatial directions and its correction row is integrable before finite
linearity. Positive probability sources with a genuine active pole gap
derive actual canonical C-infinity; primary finite iterated calculus
identifies the Hessian of their literal signed velocity sum.

The resulting identity holds on a neighborhood, with a half-gap derived
internally. It therefore supports ALL actual spatial derivatives, rather
than substituting only a pointwise row identity. Weighted source-velocity
L1 remains an honest generic input to be derived by finite canonical
Fubini in the application. No material derivative, desired integral,
centroid direction, analytic certificate or derivative norm is supplied.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialCentroidAlgebra
open Set Filter MeasureTheory Euler
open scoped Topology

variable {ι:Type*}

def velocity (s:Finset ι) (c:ι→ℝ) (μ:ι→Plane→ℝ) (x:Plane):Plane:=
  ∑p∈s,c p • canonicalVelocity (μ p) x

def field (s:Finset ι) (c:ι→ℝ) (μ:ι→Plane→ℝ) (v:Plane) (u:Plane→Plane) (x:Plane):Plane→L[ℝ]Plane:=
  ∑p∈s,ExteriorMaterialAnalytic.field (fun y=>c p*μ p y) v u x

theorem scaled_change (c:ℝ) {μ:Plane→ℝ} {u:Plane→Plane}
    (hμ:Integrable μ volume) (hμu:Integrable (fun y=>μ y • u y) volume)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖) (v w:Plane):
    Integrable (ExteriorMaterialRate.materialDensity (fun y=>c*μ y) x v u) volume ∧
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>c*μ y) x w u) volume ∧
      Integrable (fun y:Plane=>(c*μ y) • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-w)) volume ∧
      ExteriorMaterialAnalytic.field (fun y=>c*μ y) v u x=
        ExteriorMaterialAnalytic.field (fun y=>c*μ y) w u x+
          c • (fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x (v-w)):=by
  have hh:=MaterialDirectionCorrection.material_change hμ hμu hd hgap v w
  have hScal (v:Plane):ExteriorMaterialAnalytic.field (fun y=>c*μ y) v u x=
      c • ExteriorMaterialAnalytic.field μ v u x:=by
    simp only [ExteriorMaterialAnalytic.field,ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]
  have hI (v:Plane) (hi:Integrable (ExteriorMaterialRate.materialDensity μ x v u) volume):
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>c*μ y) x v u) volume:=by
    apply (hi.smul c).congr
    exact Eventually.of_forall (fun y=>by ext a;simp [ExteriorMaterialRate.materialDensity,mul_smul])
  have hDir:Integrable (fun y:Plane=>(c*μ y) • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-w)) volume:=by
    apply (hh.2.2.1.smul c).congr
    exact Eventually.of_forall (fun y=>by ext a;simp [mul_smul])
  refine ⟨hI v hh.1,hI w hh.2.1,hDir,?_⟩
  rw [hScal v,hScal w,hh.2.2.2,smul_add]

theorem finite_change (s:Finset ι) (c:ι→ℝ) (μ:ι→Plane→ℝ) (u:Plane→Plane)
    (hμ:∀p∈s,Integrable (μ p) volume)
    (hμu:∀p∈s,Integrable (fun y=>μ p y • u y) volume)
    (hpos:∀p∈s,∀ᵐy ∂(volume:Measure Plane),0≤μ p y)
    (hmass:∀p∈s,(∫y:Plane,μ p y)=1) {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀p∈s,∀ᵐy ∂(volume:Measure Plane),μ p y≠0→d≤‖x-y‖) (v w:Plane):
    (∀p∈s,Integrable (ExteriorMaterialRate.materialDensity (fun y=>c p*μ p y) x v u) volume ∧
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>c p*μ p y) x w u) volume ∧
      Integrable (fun y:Plane=>(c p*μ p y) • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-w)) volume) ∧
      field s c μ v u x=field s c μ w u x+fderiv ℝ (fderiv ℝ (velocity s c μ)) x (v-w):=by
  have hEach (p:ι) (hp:p∈s):=scaled_change (c p) (hμ p hp) (hμu p hp) hd (hgap p hp) v w
  have hC (p:ι) (hp:p∈s):ContDiffAt ℝ (⊤:ℕ∞) (canonicalVelocity (μ p)) x:=
    (SeparatedCanonicalAllDerivatives.all_orders (hμ p hp) (hpos p hp) (hmass p hp) hd (hgap p hp) 2).2.2.1
  have hC2 (p:ι) (hp:p∈s):ContDiffAt ℝ 2 (canonicalVelocity (μ p)) x:=
    (hC p hp).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have hJet:iteratedFDeriv ℝ 2 (velocity s c μ) x=
      ∑p∈s,c p • iteratedFDeriv ℝ 2 (canonicalVelocity (μ p)) x:=by
    rw [show velocity s c μ=(fun z=>∑p∈s,c p • canonicalVelocity (μ p) z) from rfl]
    rw [iteratedFDeriv_fun_sum_apply (fun p hp=>(hC2 p hp).const_smul (c p))]
    exact Finset.sum_congr rfl (fun p hp=>iteratedFDeriv_const_smul_apply' (hC2 p hp))
  have hHessian:fderiv ℝ (fderiv ℝ (velocity s c μ)) x (v-w)=
      ∑p∈s,c p • (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p))) x (v-w)):=by
    ext a
    have he:=congrArg (fun M=>M ![v-w,a]) hJet
    simpa only [iteratedFDeriv_two_apply,sum_apply,smul_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,add_apply,smul_apply] using he
  refine ⟨fun p hp=>⟨(hEach p hp).1,(hEach p hp).2.1,(hEach p hp).2.2.1⟩,?_⟩
  change (∑p∈s,ExteriorMaterialAnalytic.field (fun y=>c p*μ p y) v u x)=_
  calc
    _=∑p∈s,(ExteriorMaterialAnalytic.field (fun y=>c p*μ p y) w u x+
        c p • (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p))) x (v-w))):=
      Finset.sum_congr rfl (fun p hp=>(hEach p hp).2.2.2)
    _=(∑p∈s,ExteriorMaterialAnalytic.field (fun y=>c p*μ p y) w u x)+
        ∑p∈s,c p • (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p))) x (v-w)):=Finset.sum_add_distrib
    _=_:=by rw [hHessian];rfl

theorem finite_change_near (s:Finset ι) (c:ι→ℝ) (μ:ι→Plane→ℝ) (u:Plane→Plane)
    (hμ:∀p∈s,Integrable (μ p) volume)
    (hμu:∀p∈s,Integrable (fun y=>μ p y • u y) volume)
    (hpos:∀p∈s,∀ᵐy ∂(volume:Measure Plane),0≤μ p y)
    (hmass:∀p∈s,(∫y:Plane,μ p y)=1) {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀p∈s,∀ᵐy ∂(volume:Measure Plane),μ p y≠0→d≤‖x-y‖) (v w:Plane):
    field s c μ v u=ᶠ[𝓝 x] fun z=>field s c μ w u z+
      fderiv ℝ (fderiv ℝ (velocity s c μ)) z (v-w):=by
  filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with z hz
  have hz':‖x-z‖<d/2:=by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
  have hNear:∀p∈s,∀ᵐy ∂(volume:Measure Plane),μ p y≠0→d/2≤‖z-y‖:=by
    intro p hp
    filter_upwards [hgap p hp] with y hy hn
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y,hy hn]
  exact (finite_change s c μ u hμ hμu hpos hmass (half_pos hd) hNear v w).2

theorem field_smooth (s:Finset ι) (c:ι→ℝ) (μ:ι→Plane→ℝ) (u:Plane→Plane)
    (hμ:∀p∈s,Integrable (μ p) volume)
    (hμu:∀p∈s,Integrable (fun y=>μ p y • u y) volume)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀p∈s,∀ᵐy ∂(volume:Measure Plane),μ p y≠0→d≤‖x-y‖) (v:Plane):
    ContDiffAt ℝ (⊤:ℕ∞) (field s c μ v u) x:=by
  apply ContDiffAt.sum
  intro p hp
  have hIU:Integrable (fun y=>(c p*μ p y) • u y) volume:=by
    apply ((hμu p hp).smul (c p)).congr
    exact Eventually.of_forall (fun y=>by simp only [Pi.smul_apply,mul_smul])
  have hG:∀ᵐy ∂(volume:Measure Plane),c p*μ p y≠0→d≤‖x-y‖:=
    (hgap p hp).mono (fun y hy hn=>hy (right_ne_zero_of_mul hn))
  exact (MaterialDirectionCorrection.smooth_material ((hμ p hp).const_mul (c p)) hIU hd hG v).2

end EulerLean.Patch.NonselfMaterialCentroidAlgebra
