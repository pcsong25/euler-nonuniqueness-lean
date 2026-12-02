/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Euler.RieszLpWeakPoisson
import EulerLean.Euler.CanonicalGlobalLpContinuity

/-! Genuine Lr pressure from an L(2r) plane velocity, r>1.
Products belong to Lr before classes or actual Riesz images are formed.
The FOUR bounded operators are fixed by r before all velocity data/tests.
This is spatial Poisson testing, not the momentum equation or its gauge.

The product/norm/finite-sum testing argument generalizes the owned
L2PressurePoisson and CanonicalL3Pressure proofs, which adapt the READ ONLY
LeanPDE pin188c7213dc6d05ac2eb37bfaa612fac638d51d4e EuclideanFields,
RieszPressure and RieszPressure/Sobolev files recorded in L2PressurePoisson.
This is a new real finite-r construction from the proved bounded operators,
not an unchanged port or the private non-L2 zero fallback. The Apache
license is LICENSES/LeanPDE-Apache-2.0.txt; no private-library edit/import.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalLpPressure
open MeasureTheory Set Filter RieszGradientL2 SmoothCanonicalRieszL2
open scoped ENNReal Topology

private theorem holder_product {r : ℝ} (hr:0<r) :
    ENNReal.HolderTriple (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r))
      (ENNReal.ofReal r) := by
  constructor
  have h2 : 0<2*r := mul_pos (by norm_num) hr
  simp_rw [←ENNReal.ofReal_inv_of_pos h2]
  rw [←ENNReal.ofReal_add (inv_nonneg.mpr h2.le) (inv_nonneg.mpr h2.le),
    ←ENNReal.ofReal_inv_of_pos hr]
  congr 1
  field_simp [hr.ne']
  ring

private def product (u:Plane→Plane) (i j:Fin 2) (x:Plane) : ℝ :=
  coordinateDual i (u x)*coordinateDual j (u x)

private theorem memLp_product {r:ℝ} (hr:0<r) {u:Plane→Plane}
    (hu:MemLp u (ENNReal.ofReal (2*r)) volume) (i j:Fin 2) :
    MemLp (product u i j) (ENNReal.ofReal r) volume := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r))
      (ENNReal.ofReal r) := holder_product hr
  exact (hu.continuousLinearMap_comp (coordinateDual j)).mul'
    (hu.continuousLinearMap_comp (coordinateDual i))

private theorem norm_component_le (u:Plane→Plane) (i:Fin 2) (x:Plane) :
    ‖coordinateDual i (u x)‖≤‖u x‖ := by
  fin_cases i
  · simpa [coordinateDual,Real.norm_eq_abs] using Complex.abs_re_le_norm (u x)
  · simpa [coordinateDual,Real.norm_eq_abs] using Complex.abs_im_le_norm (u x)

private theorem norm_product_class_le {r:ℝ} (hr:0<r) {u:Plane→Plane}
    (hu:MemLp u (ENNReal.ofReal (2*r)) volume) (i j:Fin 2) :
    ‖(memLp_product hr hu i j).toLp (product u i j)‖≤
      (eLpNorm u (ENNReal.ofReal (2*r)) volume).toReal^2 := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r))
      (ENNReal.ofReal r) := holder_product hr
  have hi:=hu.continuousLinearMap_comp (coordinateDual i)
  have hj:=hu.continuousLinearMap_comp (coordinateDual j)
  have hb : eLpNorm (product u i j) (ENNReal.ofReal r) volume≤
      eLpNorm (fun x=>coordinateDual i (u x)) (ENNReal.ofReal (2*r)) volume*
        eLpNorm (fun x=>coordinateDual j (u x)) (ENNReal.ofReal (2*r)) volume := by
    exact eLpNorm_smul_le_mul_eLpNorm (𝕜:=ℝ)
      hj.aestronglyMeasurable hi.aestronglyMeasurable
  have hc (k:Fin 2) : eLpNorm (fun x=>coordinateDual k (u x))
      (ENNReal.ofReal (2*r)) volume≤eLpNorm u (ENNReal.ofReal (2*r)) volume :=
    eLpNorm_mono (norm_component_le u k)
  rw [Lp.norm_toLp,pow_two]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hi.eLpNorm_ne_top hj.eLpNorm_ne_top)
    hb).trans ?_
  rw [ENNReal.toReal_mul]
  exact mul_le_mul (ENNReal.toReal_mono hu.eLpNorm_ne_top (hc i))
    (ENNReal.toReal_mono hu.eLpNorm_ne_top (hc j))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem bilinear_sum (B:Plane→L[ℝ]Plane→L[ℝ]ℝ) (z:Plane) :
    (∑i:Fin 2,∑j:Fin 2,coordinateDual i z*coordinateDual j z*B (basis i) (basis j))=
      B z z := by
  have hz : z=z.re •(1:Plane)+z.im •Complex.I := by apply Complex.ext <;> simp
  simp only [Fin.sum_univ_two]
  simp only [coordinateDual,basis_zero,basis_one,Fin.isValue,ite_true,
    show ¬(1:Fin 2)=0 from by decide,ite_false,Complex.reCLM_apply,Complex.imCLM_apply]
  conv_rhs => rw [hz]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

private def operator {r:ℝ} [Fact (1≤ENNReal.ofReal r)] (hr:1<r) (i j:Fin 2) :
    Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) :=
  Classical.choose (RieszLpWeakPoisson.exists_bounded_weak_poisson hr i j)

def pressure {r:ℝ} [Fact (1≤ENNReal.ofReal r)] (hr:1<r) {u:Plane→Plane}
    (hu:MemLp u (ENNReal.ofReal (2*r)) volume) :
    Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) :=
  ∑i:Fin 2,∑j:Fin 2,operator hr i j
    ((memLp_product (zero_lt_one.trans hr) hu i j).toLp (product u i j))

theorem pressure_properties {r:ℝ} [Fact (1≤ENNReal.ofReal r)] (hr:1<r)
    {u:Plane→Plane} (hu:MemLp u (ENNReal.ofReal (2*r)) volume) :
    ‖pressure hr hu‖≤4*(RieszLpBounds.finiteConstant r/(2*Real.pi))*
      (eLpNorm u (ENNReal.ofReal (2*r)) volume).toReal^2 ∧
    ∀(ψ:Plane→ℝ),ContDiff ℝ (⊤:ℕ∞) ψ→HasCompactSupport ψ→
      Integrable (fun x:Plane=>pressure hr hu x*Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x:Plane=>fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) volume ∧
      (∫x:Plane,pressure hr hu x*Laplacian.laplacian ψ x)=
        -(∫x:Plane,fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) := by
  let f (i j:Fin 2) : Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) :=
    (memLp_product (zero_lt_one.trans hr) hu i j).toLp (product u i j)
  let C:=RieszLpBounds.finiteConstant r/(2*Real.pi)
  have hC:0≤C:=div_nonneg (RieszLpBounds.finiteConstant_nonneg hr) (by positivity)
  have hNorm (i j:Fin 2) : ‖operator hr i j (f i j)‖≤
      C*(eLpNorm u (ENNReal.ofReal (2*r)) volume).toReal^2 := by
    exact ((Classical.choose_spec
      (RieszLpWeakPoisson.exists_bounded_weak_poisson hr i j)).1 (f i j)).trans
        (mul_le_mul_of_nonneg_left (norm_product_class_le (zero_lt_one.trans hr) hu i j) hC)
  constructor
  · calc
      _≤∑i:Fin 2,∑j:Fin 2,‖operator hr i j (f i j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>norm_sum_le _ _)
      _≤∑_i:Fin 2,∑_j:Fin 2,C*(eLpNorm u (ENNReal.ofReal (2*r)) volume).toReal^2 :=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hNorm i j
      _=_ := by simp; ring
  intro ψ hψ hc
  let g:Plane→ℝ:=Laplacian.laplacian ψ
  let h (i j:Fin 2) (x:Plane) : ℝ:=fderiv ℝ (fderiv ℝ ψ) x (basis i) (basis j)
  have hTest (i j:Fin 2) :
      Integrable (fun x:Plane=>operator hr i j (f i j) x*g x) volume ∧
      Integrable (fun x:Plane=>f i j x*h i j x) volume ∧
      (∫x:Plane,operator hr i j (f i j) x*g x)=-(∫x:Plane,f i j x*h i j x) :=
    (Classical.choose_spec (RieszLpWeakPoisson.exists_bounded_weak_poisson hr i j)).2.2
      (f i j) ψ hψ hc
  have hRep (i j:Fin 2) : (f i j:Plane→ℝ)=ᵐ[volume] product u i j :=
    (memLp_product (zero_lt_one.trans hr) hu i j).coeFn_toLp
  have hInt (i j:Fin 2) : Integrable (fun x:Plane=>product u i j x*h i j x) volume :=
    (hTest i j).2.1.congr ((hRep i j).fun_mul (Eventually.of_forall fun _=>rfl))
  have hEq (i j:Fin 2) : (∫x:Plane,operator hr i j (f i j) x*g x)=
      -(∫x:Plane,product u i j x*h i j x) := by
    rw [(hTest i j).2.2]
    congr 1
    exact integral_congr_ae ((hRep i j).fun_mul (Eventually.of_forall fun _=>rfl))
  have hPEq : (pressure hr hu:Plane→ℝ)=ᵐ[volume]
      fun x=>∑i:Fin 2,∑j:Fin 2,operator hr i j (f i j) x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun i:Fin 2=>∑j:Fin 2,operator hr i j (f i j)),
      ae_all_iff.2 fun i:Fin 2=>Lp.coeFn_finsetSum Finset.univ
        (fun j:Fin 2=>operator hr i j (f i j))] with x hi hj
    change (∑i:Fin 2,∑j:Fin 2,operator hr i j (f i j)) x=_
    rw [hi,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _=>by rw [hj i,Finset.sum_apply]
  have hPSum : (fun x:Plane=>pressure hr hu x*g x)=ᵐ[volume]
      fun x=>∑i:Fin 2,∑j:Fin 2,operator hr i j (f i j) x*g x := by
    filter_upwards [hPEq] with x hx
    rw [hx,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_mul _ _ _
  have hQ (x:Plane) : (∑i:Fin 2,∑j:Fin 2,product u i j x*h i j x)=
      fderiv ℝ (fderiv ℝ ψ) x (u x) (u x) :=
    bilinear_sum (fderiv ℝ (fderiv ℝ ψ) x) (u x)
  have hIP : Integrable (fun x:Plane=>pressure hr hu x*g x) volume :=
    (integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hTest i j).1).congr
      hPSum.symm
  have hIQ : Integrable (fun x:Plane=>fderiv ℝ (fderiv ℝ ψ) x (u x) (u x)) volume :=
    (integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hInt i j).congr
      (Eventually.of_forall hQ)
  refine ⟨hIP,hIQ,?_⟩
  rw [integral_congr_ae hPSum,
    integral_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(hTest i j).1]
  simp_rw [integral_finsetSum _ fun j _=>(hTest _ j).1,hEq,Finset.sum_neg_distrib]
  congr 1
  calc
    _=(∫x:Plane,∑i:Fin 2,∑j:Fin 2,product u i j x*h i j x) := by
      rw [integral_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hInt i j]
      exact Finset.sum_congr rfl fun i _=>(integral_finsetSum _ fun j _=>hInt i j).symm
    _=_ := integral_congr_ae (Eventually.of_forall hQ)

theorem continuous_pressure {r:ℝ} [Fact (1≤ENNReal.ofReal r)] (hr:1<r)
    {u:ℝ→Plane→Plane} {hp2:1≤ENNReal.ofReal (2*r)}
    (hu:StrongLpPath u (ENNReal.ofReal (2*r)) hp2 volume) :
    Continuous (fun t:Icc (0:ℝ) 1=>pressure hr (hu.memLp t t.2)) := by
  let : Fact (1≤ENNReal.ofReal (2*r)) := ⟨hp2⟩
  let : ENNReal.HolderTriple (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r))
      (ENNReal.ofReal r) := holder_product (zero_lt_one.trans hr)
  let v (t:Icc (0:ℝ) 1) : Lp Plane (ENNReal.ofReal (2*r)) (volume:Measure Plane) :=
    (hu.memLp t t.2).toLp (u t)
  let l (i:Fin 2) := (coordinateDual i).compLpL (ENNReal.ofReal (2*r)) (volume:Measure Plane)
  have hv : Continuous v := hu.continuous
  have hl (i:Fin 2) : Continuous (fun t:Icc (0:ℝ) 1=>l i (v t)) :=
    (l i).continuous.comp hv
  let H := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume:Measure Plane)
    (ENNReal.ofReal (2*r)) (ENNReal.ofReal (2*r)) (ENNReal.ofReal r)
  have hc (i j:Fin 2) : Continuous (fun t:Icc (0:ℝ) 1=>
      (memLp_product (zero_lt_one.trans hr) (hu.memLp t t.2) i j).toLp (product (u t) i j)) := by
    have hCont := (H.continuous.comp (hl i)).clm_apply (hl j)
    apply hCont.congr
    intro t
    apply Lp.ext
    have hH := ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℝ ℝ)
      (r:=ENNReal.ofReal r) (l i (v t)) (l j (v t))
    have hi := (coordinateDual i).coeFn_compLpL (v t)
    have hj := (coordinateDual j).coeFn_compLpL (v t)
    filter_upwards [hH,hi,hj,(hu.memLp t t.2).coeFn_toLp,
      (memLp_product (zero_lt_one.trans hr) (hu.memLp t t.2) i j).coeFn_toLp]
      with x hH hi hj hv hf
    change ((ContinuousLinearMap.mul ℝ ℝ).holder (ENNReal.ofReal r)
      (l i (v t)) (l j (v t))) x=_
    rw [hH]
    change (l i (v t)) x*(l j (v t)) x=_
    rw [hi,hj,hv,hf]
    rfl
  change Continuous (fun t:Icc (0:ℝ) 1=>∑i:Fin 2,∑j:Fin 2,operator hr i j
    ((memLp_product (zero_lt_one.trans hr) (hu.memLp t t.2) i j).toLp (product (u t) i j)))
  exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
    (operator hr i j).continuous.comp (hc i j)

end EulerLean.Euler.CanonicalLpPressure
