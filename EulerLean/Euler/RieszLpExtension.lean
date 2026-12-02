import EulerLean.Euler.RieszLpBounds
import EulerLean.Foundation.LpTwoDense
import Mathlib.Analysis.Normed.Operator.Extend

/-! Genuine bounded finite-Lr double-Riesz extension.
The original L2/Lr estimate derives the actual Riesz norm bound; the SAME
Lr classes whose representatives are L2 form a genuine dense real submodule.
The bounded extension and its agreement with the original L2 operator are
proved from that density and estimate. No incoming extension, desired norm
certificate, pressure identity or PDE assumption is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.RieszLpDenseCore
open Set Filter MeasureTheory RieszGradientL2
open scoped ENNReal

private theorem riesz_finite_bound {r : ℝ} (hr : 1<r) (i j : Fin 2)
    {f : Plane→ℝ} (hf2 : MemLp f 2 volume)
    (hfr : MemLp f (ENNReal.ofReal r) volume) :
    MemLp (riesz i j (hf2.toLp f) : Plane→ℝ) (ENNReal.ofReal r) volume ∧
      (eLpNorm (riesz i j (hf2.toLp f) : Plane→ℝ) (ENNReal.ofReal r) volume).toReal ≤
        (RieszLpBounds.finiteConstant r/(2*Real.pi)) *
          (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
  have hT := RieszLpBounds.operator_finite_bound hr hf2 hfr
  have hR := RieszLpDuality.memLp_and_norm_riesz_of_operator i j (hf2.toLp f) hT.1
  refine ⟨hR.1,?_⟩
  calc
    _ ≤ (2*Real.pi)⁻¹ * (eLpNorm (operator (hf2.toLp f) : Plane→Plane→L[ℝ]Plane)
        (ENNReal.ofReal r) volume).toReal := hR.2
    _ ≤ (2*Real.pi)⁻¹ * (RieszLpBounds.finiteConstant r *
        (eLpNorm f (ENNReal.ofReal r) volume).toReal) :=
      mul_le_mul_of_nonneg_left hT.2 (by positivity)
    _ = _ := by ring

private def core (r : ℝ) : Submodule ℝ (Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) where
  carrier := {f | MemLp (f : Plane→ℝ) 2 volume}
  zero_mem' := MemLp.ae_eq (Lp.coeFn_zero ℝ (ENNReal.ofReal r) volume).symm MemLp.zero
  add_mem' {f g} hf hg := MemLp.ae_eq (Lp.coeFn_add f g).symm (hf.add hg)
  smul_mem' c f hf := MemLp.ae_eq (Lp.coeFn_smul c f).symm (hf.const_smul c)

private theorem core_dense {r : ℝ} [Fact (1≤ENNReal.ofReal r)] (hr : 1<r) :
    Dense (core r : Set (Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane))) := by
  exact LpTwoDense.dense_memLp_two (by exact ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hr)))
    ENNReal.ofReal_ne_top

private def toL2 (r : ℝ) : core r →ₗ[ℝ] RealL2 where
  toFun f := f.property.toLp (f.val : Plane→ℝ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f+g).property.coeFn_toLp, f.property.coeFn_toLp,
      g.property.coeFn_toLp, Lp.coeFn_add f.val g.val,
      Lp.coeFn_add (f.property.toLp (f.val : Plane→ℝ))
        (g.property.toLp (g.val : Plane→ℝ))] with x hsum hf hg hfg h2sum
    exact hsum.trans (hfg.trans ((congrArg₂ (fun a b : ℝ => a+b) hf hg).symm.trans h2sum.symm))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(c • f).property.coeFn_toLp, f.property.coeFn_toLp,
      Lp.coeFn_smul c f.val, Lp.coeFn_smul c (f.property.toLp (f.val : Plane→ℝ))]
      with x hsum hf hcf h2cf
    simpa only [RingHom.id_apply] using
      hsum.trans (hcf.trans ((congrArg (fun a : ℝ => c • a) hf).symm.trans h2cf.symm))

private theorem core_riesz_memLp {r : ℝ} (hr : 1<r) (i j : Fin 2) (f : core r) :
    MemLp (riesz i j (toL2 r f) : Plane→ℝ) (ENNReal.ofReal r) volume :=
  (riesz_finite_bound hr i j f.property (Lp.memLp f.val)).1

private def coreRiesz {r : ℝ} (hr : 1<r) (i j : Fin 2) :
    core r →ₗ[ℝ] Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) where
  toFun f := (core_riesz_memLp hr i j f).toLp (riesz i j (toL2 r f) : Plane→ℝ)
  map_add' f g := by
    have he : riesz i j (toL2 r (f+g)) = riesz i j (toL2 r f)+riesz i j (toL2 r g) := by
      rw [map_add,map_add]
    calc
      _ = ((core_riesz_memLp hr i j f).add (core_riesz_memLp hr i j g)).toLp
          ((riesz i j (toL2 r f) : Plane→ℝ)+(riesz i j (toL2 r g) : Plane→ℝ)) := by
        apply MemLp.toLp_congr
        rw [he]
        exact Lp.coeFn_add _ _
      _ = _ := MemLp.toLp_add _ _
  map_smul' c f := by
    have he : riesz i j (toL2 r (c • f)) = c • riesz i j (toL2 r f) := by
      rw [map_smul,map_smul]
    apply Lp.ext
    filter_upwards [(core_riesz_memLp hr i j (c • f)).coeFn_toLp,
      (core_riesz_memLp hr i j f).coeFn_toLp,
      Lp.coeFn_smul c (riesz i j (toL2 r f)),
      Lp.coeFn_smul c ((core_riesz_memLp hr i j f).toLp (riesz i j (toL2 r f) : Plane→ℝ))]
      with x hsum hf hcf h2cf
    have heAt := congrArg (fun v : RealL2 => v x) he
    simpa only [RingHom.id_apply] using
      hsum.trans (heAt.trans (hcf.trans ((congrArg (fun a : ℝ => c • a) hf).symm.trans h2cf.symm)))

private theorem norm_coreRiesz_le {r : ℝ} [Fact (1≤ENNReal.ofReal r)]
    (hr : 1<r) (i j : Fin 2) (f : core r) :
    ‖coreRiesz hr i j f‖ ≤ (RieszLpBounds.finiteConstant r/(2*Real.pi))*‖f.val‖ := by
  rw [coreRiesz,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp,Lp.norm_def]
  exact (riesz_finite_bound hr i j f.property (Lp.memLp f.val)).2

private theorem core_denseRange {r : ℝ} [Fact (1≤ENNReal.ofReal r)] (hr : 1<r) :
    DenseRange (core r).subtype := by
  change DenseRange ((↑) : core r → Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane))
  apply denseRange_subtype_val.mpr
  exact (core_dense hr).mono (fun _ hx=>hx)

private def extension {r : ℝ} [Fact (1≤ENNReal.ofReal r)] (hr : 1<r) (i j : Fin 2) :
    Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) :=
  (coreRiesz hr i j).extendOfNorm (core r).subtype

private theorem extension_on_core {r : ℝ} [Fact (1≤ENNReal.ofReal r)]
    (hr : 1<r) (i j : Fin 2) (f : core r) :
    extension hr i j f.val=coreRiesz hr i j f := by
  have hb : ∀x : core r, ‖coreRiesz hr i j x‖ ≤
      (RieszLpBounds.finiteConstant r/(2*Real.pi))*‖(core r).subtype x‖ := norm_coreRiesz_le hr i j
  change (coreRiesz hr i j).extendOfNorm (core r).subtype ((core r).subtype f)=_
  exact LinearMap.extendOfNorm_eq (f:=coreRiesz hr i j) (e:=(core r).subtype)
    (core_denseRange hr) ⟨_,hb⟩ f

private theorem norm_extension_le {r : ℝ} [Fact (1≤ENNReal.ofReal r)]
    (hr : 1<r) (i j : Fin 2) (f : Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) :
    ‖extension hr i j f‖≤(RieszLpBounds.finiteConstant r/(2*Real.pi))*‖f‖ := by
  have hb : ∀x : core r, ‖coreRiesz hr i j x‖ ≤
      (RieszLpBounds.finiteConstant r/(2*Real.pi))*‖(core r).subtype x‖ := norm_coreRiesz_le hr i j
  change ‖(coreRiesz hr i j).extendOfNorm (core r).subtype f‖≤_
  exact LinearMap.norm_extendOfNorm_apply_le (f:=coreRiesz hr i j) (e:=(core r).subtype)
    (core_denseRange hr) (RieszLpBounds.finiteConstant r/(2*Real.pi)) hb f

private theorem extension_agrees {r : ℝ} [Fact (1≤ENNReal.ofReal r)]
    (hr : 1<r) (i j : Fin 2) {f : Plane→ℝ}
    (hf2 : MemLp f 2 volume) (hfr : MemLp f (ENNReal.ofReal r) volume) :
    (extension hr i j (hfr.toLp f) : Plane→ℝ) =ᵐ[volume]
      (riesz i j (hf2.toLp f) : Plane→ℝ) := by
  let cf : core r := ⟨hfr.toLp f,MemLp.ae_eq hfr.coeFn_toLp.symm hf2⟩
  have he : toL2 r cf=hf2.toLp f :=
    MemLp.toLp_congr cf.property hf2 hfr.coeFn_toLp
  have hC : extension hr i j (hfr.toLp f)=coreRiesz hr i j cf :=
    extension_on_core hr i j cf
  rw [hC]
  exact (core_riesz_memLp hr i j cf).coeFn_toLp.trans (by rw [he])

theorem exists_bounded_extension {r : ℝ} (hr : 1<r) (i j : Fin 2) :
    letI : Fact (1≤ENNReal.ofReal r) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le⟩
    ∃ T : Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) →L[ℝ]
        Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane),
      (∀f,‖T f‖≤(RieszLpBounds.finiteConstant r/(2*Real.pi))*‖f‖) ∧
      ∀(f:Plane→ℝ)(hf2:MemLp f 2 volume)(hfr:MemLp f (ENNReal.ofReal r) volume),
        (T (hfr.toLp f):Plane→ℝ) =ᵐ[volume] (riesz i j (hf2.toLp f):Plane→ℝ) := by
  let : Fact (1≤ENNReal.ofReal r) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le⟩
  exact ⟨extension hr i j,norm_extension_le hr i j,fun _ hf2 hfr=>extension_agrees hr i j hf2 hfr⟩

end EulerLean.Euler.RieszLpDenseCore
