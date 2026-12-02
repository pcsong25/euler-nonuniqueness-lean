import EulerLean.Patch.AdaptedRateDecomposition

/-!
# Actual material chain rule from the literal scalar and correction derivative

Source PDF pp.78--79. Differentiability of the ORIGINAL full parameter
scalar (derived separately from actual matching C1 data) and the TRUE
HasDerivAt of its LITERAL parameterCorrection give the actual material
chain rule. The source time-bound producer proves that correction jet;
it need not come from any raw time derivative of the prescribed stream.

The actual scalar/frame identity gives the genuine spatial derivative
before the material directions are added. First-order parameter jets
and actual derivative uniqueness identify the temporal contribution.
The same24th parameterPower and exact inverse rotation are retained,
including the origin. At theta-prime=Omega the full rotating subtraction
has the original sign. No Pe temporal smoothness, assigned jet, PDE,
weighted-integrability or moment-growth law is an input or conclusion.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedRateChainC1
open Set Filter Euler AdaptedRadius AdaptedParameterScalar AdaptedRateDecomposition
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hasDerivAt_parameterPower (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ×Plane → ℝ} {a : ℝ → Parameters ι} {t q : ℝ} {y : Plane}
    (h : HasDerivAt (fun s=>parameterCorrection ε i Ψ (a s,y)) q t) :
    HasDerivAt (fun s=>parameterPower ε i Ψ (a s,y))
      (24*parameterPower ε i Ψ (a t,y)*q) t := by
  have hd := ((h.const_mul 24).exp).const_mul ((‖y‖^2)^12)
  convert! hd using 1
  norm_num only [parameterPower,adaptedPower,parameterCorrection,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem fderiv_parameterPower_apply (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ×Plane → ℝ} {a : Parameters ι} {y : Plane}
    (hScalar : DifferentiableAt ℝ (scalar ε i Ψ) (a,framePoint i a y)) (v : Plane) :
    fderiv ℝ (fun z=>parameterPower ε i Ψ (a,z)) y v=
      fderiv ℝ (scalar ε i Ψ) (a,framePoint i a y)
        (0,rotation (Circle.exp a.2.2.1) v) := by
  have hf : HasFDerivAt (fun z=>framePoint i a z)
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap y := by
    convert! (hasFDerivAt_const (a.2.1 i) y).add
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap.hasFDerivAt using 1
    simp only [zero_add]
  have hd := hScalar.hasFDerivAt.comp y ((hasFDerivAt_const a y).prodMk hf)
  have he : (fun z=>parameterPower ε i Ψ (a,z))=
      fun z=>scalar ε i Ψ (a,framePoint i a z) :=
    funext (fun z=>(scalar_framePoint ε i Ψ a z).symm)
  rw [he]
  change fderiv ℝ (scalar ε i Ψ ∘ fun z=>(a,framePoint i a z)) y v=_
  rw [hd.fderiv]
  rfl

theorem material_chain (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ×Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t q : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t)
    (hScalar : DifferentiableAt ℝ (scalar ε i Ψ) (a t,framePoint i (a t) y))
    (hCorrection : HasDerivAt (fun s=>parameterCorrection ε i Ψ (a s,y)) q t)
    (v : Plane) :
    fderiv ℝ (scalar ε i Ψ) (a t,framePoint i (a t) y) (a',v)=
      24*parameterPower ε i Ψ (a t,y)*q+
      fderiv ℝ (fun z=>parameterPower ε i Ψ (a t,z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm
          (v-(a'.2.1 i+a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)))) := by
  let w:=a'.2.1 i+a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)
  have hpath : HasDerivAt (fun s=>(a s,framePoint i (a s) y)) (a',w) t :=
    ha.prodMk (hasDerivAt_framePoint i ha y)
  have ht0 := hScalar.hasFDerivAt.comp_hasDerivAt t hpath
  have ht : HasDerivAt (fun s=>parameterPower ε i Ψ (a s,y))
      (fderiv ℝ (scalar ε i Ψ) (a t,framePoint i (a t) y) (a',w)) t := by
    convert! ht0 using 1
    exact funext (fun s=>(scalar_framePoint ε i Ψ (a s) y).symm)
  have htime := ht.unique (hasDerivAt_parameterPower ε i hCorrection)
  rw [fderiv_parameterPower_apply ε i hScalar,
    LinearIsometryEquiv.apply_symm_apply,←htime]
  rw [←map_add]
  congr 1
  simp only [Prod.mk_add_mk,add_zero]
  congr 1
  dsimp only [w]
  abel

theorem material_chain_source_angle (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ×Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t q : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t) (hθ : a'.2.2.1=(a t).2.2.2)
    (hScalar : DifferentiableAt ℝ (scalar ε i Ψ) (a t,framePoint i (a t) y))
    (hCorrection : HasDerivAt (fun s=>parameterCorrection ε i Ψ (a s,y)) q t)
    (v : Plane) :
    fderiv ℝ (scalar ε i Ψ) (a t,framePoint i (a t) y) (a',v)=
      24*parameterPower ε i Ψ (a t,y)*q+
      fderiv ℝ (fun z=>parameterPower ε i Ψ (a t,z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm (v-a'.2.1 i)-(a t).2.2.2 • perp y) := by
  rw [material_chain ε i ha hScalar hCorrection v]
  congr 2
  rw [show v-(a'.2.1 i+a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y))=
      (v-a'.2.1 i)-a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y) by abel,
    map_sub,map_smul,AdaptedRadius.perp_rotation,LinearIsometryEquiv.symm_apply_apply,hθ]

end EulerLean.Patch.AdaptedRateChainC1
