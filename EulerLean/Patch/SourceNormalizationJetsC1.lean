import EulerLean.Euler.CanonicalSpatialRescaling
import EulerLean.Patch.PrescribedExteriorTransport
import EulerLean.Patch.MaterialStreamHessian
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Original source normalization and genuine spatial/material jets

Source PDF p.23, (3.11): t=tin+tau*s, x=d*y, tau=d^2/Gamma.
There is NO moving translation and no subtraction of reference velocity.
The component probability density scaling d^2 is already proved in
CanonicalSpatialRescaling; this leaf concerns the actual exterior field
(tau/d)*Vphys and actual point/spatial/material derivatives.

Physical source strengths Gamma*epsilon transform to unit-magnitude
signed strengths epsilon BEFORE differentiating material rows. The
actual spatial Jacobian/Hessian scale by tau and tau*d. A genuine
physical derivative of the ORIGINAL Jacobian gives tau^2 times its
actual physical material row at the corresponding SAME frozen velocity.
The frozen index and arbitrary receiver point are independent. Interior
C1 discharges the actual derivative witness without any endpoint time
jet, joint time infinity, flow restart, density transport, numerical
bound or normalized essential-norm identity being assumed or claimed.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizationJetsC1
open Set MaterialStreamHessian
open scoped Topology

/-- The literal physical time in source (3.11). -/
def time (tin τ s : ℝ) : ℝ := tin+τ*s

/-- Source (3.11) has an unshifted spatial dilation. -/
def point (tin τ d : ℝ) (p : ℝ × Plane) : ℝ × Plane :=
  (time tin τ p.1,d • p.2)

def velocity (tin τ d : ℝ) (V : ℝ → Plane → Plane) (s : ℝ) (y : Plane) : Plane :=
  (τ/d) • V (time tin τ s) (d • y)

def centers {ι : Type*} (tin τ d : ℝ) (b : ι → ℝ → Plane) (i : ι) (s : ℝ) : Plane :=
  d⁻¹ • b i (time tin τ s)

/-- The literal finite point field, with circulation kept separate from
probability density, scales BEFORE any material differentiation. -/
theorem sourcePointVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) (s : ℝ) (i : ι) :
    PrescribedExteriorTransport.sourcePointVelocity ε (centers tin τ d b) (velocity tin τ d V) s i =
      (τ/d) • PrescribedExteriorTransport.sourcePointVelocity (fun j => Γ*ε j) b V (time tin τ s) i := by
  have hk (j : ι) : kernel (centers tin τ d b i s-centers tin τ d b j s)=
      d • kernel (b i (time tin τ s)-b j (time tin τ s)) := by
    unfold centers
    rw [← smul_sub]
    simpa only [Complex.real_smul,inv_inv] using
      Vortex.kernel_real_dilation d⁻¹ (b i (time tin τ s)-b j (time tin τ s))
  have hc (j : ι) : ε j*d=(τ/d)*(Γ*ε j) := by
    rw [hτ]
    field_simp
  unfold PrescribedExteriorTransport.sourcePointVelocity
  simp_rw [hk]
  rw [smul_add,Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul,smul_smul,hc]
  · simp only [velocity,centers,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]

/-- PRIMARY scalar/dilation rules identify the ORIGINAL actual spatial jet. -/
theorem spatialJacobian_velocity {d : ℝ} (hd : 0 < d) (tin τ : ℝ)
    (V : ℝ → Plane → Plane) (p : ℝ × Plane) :
    spatialJacobian (Function.uncurry (velocity tin τ d V)) p =
      τ • spatialJacobian (Function.uncurry V) (point tin τ d p) := by
  change fderiv ℝ ((τ/d) • (fun y : Plane => V (time tin τ p.1) (d • y))) p.2 = _
  rw [fderiv_const_smul_field]
  change (τ/d) • fderiv ℝ (fun y : Plane => V (time tin τ p.1) (d • y)) p.2 = _
  rw [fderiv_comp_smul (𝕜 := ℝ) (f := V (time tin τ p.1)) d,smul_smul,div_mul_cancel₀ _ hd.ne']
  rfl

/-- The Hessian is the derivative of that SAME actual spatial Jacobian. -/
theorem spatialHessian_velocity {d : ℝ} (hd : 0 < d) (tin τ : ℝ)
    (V : ℝ → Plane → Plane) (p : ℝ × Plane) :
    spatialHessian (Function.uncurry (velocity tin τ d V)) p =
      (τ*d) • spatialHessian (Function.uncurry V) (point tin τ d p) := by
  unfold spatialHessian
  simp_rw [spatialJacobian_velocity hd]
  change fderiv ℝ (τ • (fun y : Plane => spatialJacobian (Function.uncurry V)
    (time tin τ p.1,d • y))) p.2 = _
  calc
    _ = τ • fderiv ℝ (fun y : Plane => spatialJacobian (Function.uncurry V)
        (time tin τ p.1,d • y)) p.2 := by
      simpa only using! congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ)
        (f := fun y : Plane => spatialJacobian (Function.uncurry V)
          (time tin τ p.1,d • y)) τ) p.2
    _ = _ := by
      rw [fderiv_comp_smul (𝕜 := ℝ)
        (f := fun x : Plane => spatialJacobian (Function.uncurry V) (time tin τ p.1,x)) d,smul_smul]
      rfl

/-- A genuine physical spatial derivative supplies the genuine normalized derivative. -/
theorem hasFDerivAt_velocity {d : ℝ} (hd : 0 < d) (tin τ : ℝ)
    (V : ℝ → Plane → Plane) (p : ℝ × Plane)
    (hV : HasFDerivAt (V (time tin τ p.1))
      (spatialJacobian (Function.uncurry V) (point tin τ d p)) (d • p.2)) :
    HasFDerivAt (velocity tin τ d V p.1)
      (τ • spatialJacobian (Function.uncurry V) (point tin τ d p)) p.2 := by
  have hh := (hV.comp p.2 ((hasFDerivAt_id p.2).const_smul d)).const_smul (τ/d)
  convert! hh using 1
  ext w
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']

/-- ANY space-frozen physical direction scales with the true original Jacobian derivative. -/
theorem materialJacobian_velocity {d : ℝ} (hd : 0 < d) (tin τ : ℝ)
    (V : ℝ → Plane → Plane) (p : ℝ × Plane) (v : Plane)
    (hG : HasFDerivAt (spatialJacobian (Function.uncurry V))
      (fderiv ℝ (spatialJacobian (Function.uncurry V)) (point tin τ d p)) (point tin τ d p)) :
    materialJacobian (Function.uncurry (velocity tin τ d V)) ((τ/d) • v) p =
      τ^2 • materialJacobian (Function.uncurry V) v (point tin τ d p) := by
  let L : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
    (τ • ContinuousLinearMap.fst ℝ ℝ Plane).prod (d • ContinuousLinearMap.snd ℝ ℝ Plane)
  have hp : HasFDerivAt (point tin τ d) L p := by
    have hh := (L.hasFDerivAt (x := p)).const_add (tin,(0 : Plane))
    convert! hh using 1
    funext q
    change (tin+τ*q.1,d • q.2)=(tin+τ*q.1,(0 : Plane)+d • q.2)
    simp only [zero_add]
  have hh := (hG.comp p hp).const_smul τ
  have hJn : HasFDerivAt (spatialJacobian (Function.uncurry (velocity tin τ d V)))
      (τ • (fderiv ℝ (spatialJacobian (Function.uncurry V)) (point tin τ d p)).comp L) p := by
    convert! hh using 1
    funext q
    exact spatialJacobian_velocity hd tin τ V q
  unfold materialJacobian
  rw [hJn.fderiv]
  have hL : L (1,(τ/d) • v)=τ • ((1 : ℝ),v) := by
    change (τ*1,d • ((τ/d) • v))=(τ*1,τ • v)
    rw [smul_smul,mul_div_cancel₀ _ hd.ne']
  rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,hL,map_smul,smul_smul,pow_two]

/-- Same frozen index i, but an arbitrary independently chosen receiving point p. -/
theorem materialJacobian_source {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    (p : ℝ × Plane) (i : ι)
    (hG : HasFDerivAt (spatialJacobian (Function.uncurry V))
      (fderiv ℝ (spatialJacobian (Function.uncurry V)) (point tin τ d p)) (point tin τ d p)) :
    materialJacobian (Function.uncurry (velocity tin τ d V))
      (PrescribedExteriorTransport.sourcePointVelocity ε (centers tin τ d b) (velocity tin τ d V) p.1 i) p =
      τ^2 • materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity (fun j => Γ*ε j) b V (time tin τ p.1) i)
        (point tin τ d p) := by
  rw [sourcePointVelocity hd hΓ hτ]
  exact materialJacobian_velocity hd tin τ V p _ hG

/-- Actual interior C1 of the physical ORIGINAL gradient discharges the jet input. -/
theorem materialJacobian_source_of_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    (p : ℝ × Plane) (i : ι) {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) S)
    (hp : point tin τ d p ∈ S) :
    materialJacobian (Function.uncurry (velocity tin τ d V))
      (PrescribedExteriorTransport.sourcePointVelocity ε (centers tin τ d b) (velocity tin τ d V) p.1 i) p =
      τ^2 • materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity (fun j => Γ*ε j) b V (time tin τ p.1) i)
        (point tin τ d p) :=
  materialJacobian_source hd hΓ hτ tin ε b V p i
    ((hG.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt

end EulerLean.Patch.SourceNormalizationJetsC1
