import EulerLean.Euler.RieszLpExtension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Actual weak-Poisson testing for the finite-Lr Riesz extension.
Compact smooth tests give genuine dual-Lp memberships and tested products
are integrable before identities.  The continuous Holder pairing vanishes
on the actual dense L2 core, hence on all Lr.  No pressure, momentum or
Poisson certificate is an ordinary input to the final existence theorem.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.RieszLpWeakPoisson
open Set Filter MeasureTheory RieszGradientL2
open scoped ENNReal Topology

private theorem memLp_hessian_test {q : ℝ≥0∞} {ψ : Plane→ℝ}
    (hψ : ContDiff ℝ (⊤:ℕ∞) ψ) (hc : HasCompactSupport ψ) (v w : Plane) :
    MemLp (fun x=>fderiv ℝ (fderiv ℝ ψ) x v w) q volume := by
  have hB : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hψ).2).2.continuous
  apply ((hB.clm_apply continuous_const).clm_apply continuous_const).memLp_of_hasCompactSupport
  exact ((hc.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)).comp_left
    (g:=fun B : Plane→L[ℝ]Plane→L[ℝ]ℝ=>B v w) (by simp)

private theorem memLp_laplacian_test {q : ℝ≥0∞} {ψ : Plane→ℝ}
    (hψ : ContDiff ℝ (⊤:ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    MemLp (Laplacian.laplacian ψ) q volume := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  convert! (memLp_hessian_test hψ hc 1 1).add
    (memLp_hessian_test hψ hc Complex.I Complex.I) using 1
  funext x
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply]

private theorem tested_of_agreement {r q : ℝ} [Fact (1≤ENNReal.ofReal r)]
    (hr : 1<r) (hrq : r.HolderConjugate q) (i j : Fin 2)
    (T : Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) →L[ℝ]
      Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane))
    (hAgree : ∀(f:Plane→ℝ)(hf2:MemLp f 2 volume)(hfr:MemLp f (ENNReal.ofReal r) volume),
      (T (hfr.toLp f):Plane→ℝ)=ᵐ[volume](riesz i j (hf2.toLp f):Plane→ℝ))
    (f : Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane))
    {ψ : Plane→ℝ} (hψ : ContDiff ℝ (⊤:ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x:Plane=>T f x*Laplacian.laplacian ψ x) volume ∧
    Integrable (fun x:Plane=>f x*fderiv ℝ (fderiv ℝ ψ) x
      (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) volume ∧
    (∫x:Plane,T f x*Laplacian.laplacian ψ x)=
      -(∫x:Plane,f x*fderiv ℝ (fderiv ℝ ψ) x
        (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) := by
  let : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal q) := hrq.ennrealOfReal
  let : Fact (1≤ENNReal.ofReal q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.ofReal q) (ENNReal.ofReal r)⟩
  let g : Plane→ℝ := Laplacian.laplacian ψ
  let h : Plane→ℝ := fun x=>fderiv ℝ (fderiv ℝ ψ) x
    (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)
  have hg : MemLp g (ENNReal.ofReal q) volume := memLp_laplacian_test hψ hc
  have hh : MemLp h (ENNReal.ofReal q) volume := memLp_hessian_test hψ hc _ _
  have hIg (v:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) :
      Integrable (fun x:Plane=>v x*g x) volume := (Lp.memLp v).integrable_mul hg
  have hIh (v:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) :
      Integrable (fun x:Plane=>v x*h x) volume := (Lp.memLp v).integrable_mul hh
  let pair := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume:Measure Plane)
    (ENNReal.ofReal r) (ENNReal.ofReal q)
  have hPair (a:Plane→ℝ) (ha:MemLp a (ENNReal.ofReal q) volume)
      (v:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) :
      pair v (ha.toLp a)=(∫x:Plane,v x*a x) := by
    dsimp only [pair]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    change v x*(ha.toLp a) x=v x*a x
    rw [hx]
  let F : Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) →L[ℝ] ℝ :=
    ((pair.flip (hg.toLp g)).comp T)+(pair.flip (hh.toLp h))
  have hF (v:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) :
      F v=(∫x:Plane,T v x*g x)+(∫x:Plane,v x*h x) := by
    change pair (T v) (hg.toLp g)+pair v (hh.toLp h)=_
    rw [hPair g hg (T v),hPair h hh v]
  have hZero (v:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane))
      (hv2:MemLp (v:Plane→ℝ) 2 volume) : F v=0 := by
    have hOld := RieszGradientL2.weak_poisson i j (hv2.toLp (v:Plane→ℝ)) hψ hc
    have hT := hAgree (v:Plane→ℝ) hv2 (Lp.memLp v)
    rw [Lp.toLp_coeFn v (Lp.memLp v)] at hT
    have heLeft : (∫x:Plane,T v x*g x)=
        (∫x:Plane,riesz i j (hv2.toLp (v:Plane→ℝ)) x*g x) := by
      apply integral_congr_ae
      filter_upwards [hT] with x hx
      rw [hx]
    have heRight : (∫x:Plane,(hv2.toLp (v:Plane→ℝ)) x*h x)=(∫x:Plane,v x*h x) := by
      apply integral_congr_ae
      filter_upwards [hv2.coeFn_toLp] with x hx
      rw [hx]
    have he : (∫x:Plane,riesz i j (hv2.toLp (v:Plane→ℝ)) x*g x)=
        -(∫x:Plane,(hv2.toLp (v:Plane→ℝ)) x*h x) := hOld.2.2
    rw [hF,heLeft,he,heRight]
    ring
  have hDense : Dense {v:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) |
      MemLp (v:Plane→ℝ) 2 volume} :=
    LpTwoDense.dense_memLp_two (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hr)))
      ENNReal.ofReal_ne_top
  have hAll : F f=0 := hDense.induction hZero (isClosed_eq F.continuous continuous_const) f
  have hEq := hAll
  rw [hF] at hEq
  refine ⟨hIg (T f),hIh f,?_⟩
  change (∫x:Plane,T f x*g x)=-(∫x:Plane,f x*h x)
  linarith only [hEq]

theorem exists_bounded_weak_poisson {r : ℝ} (hr:1<r) (i j:Fin 2) :
    letI : Fact (1≤ENNReal.ofReal r) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le⟩
    ∃T:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane) →L[ℝ]
        Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane),
      (∀f,‖T f‖≤(RieszLpBounds.finiteConstant r/(2*Real.pi))*‖f‖) ∧
      (∀(f:Plane→ℝ)(hf2:MemLp f 2 volume)(hfr:MemLp f (ENNReal.ofReal r) volume),
        (T (hfr.toLp f):Plane→ℝ)=ᵐ[volume](riesz i j (hf2.toLp f):Plane→ℝ)) ∧
      ∀(f:Lp ℝ (ENNReal.ofReal r) (volume:Measure Plane)) (ψ:Plane→ℝ),
        ContDiff ℝ (⊤:ℕ∞) ψ→HasCompactSupport ψ→
        Integrable (fun x:Plane=>T f x*Laplacian.laplacian ψ x) volume ∧
        Integrable (fun x:Plane=>f x*fderiv ℝ (fderiv ℝ ψ) x
          (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) volume ∧
        (∫x:Plane,T f x*Laplacian.laplacian ψ x)=
          -(∫x:Plane,f x*fderiv ℝ (fderiv ℝ ψ) x
            (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)) := by
  let : Fact (1≤ENNReal.ofReal r) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le⟩
  obtain ⟨T,hNorm,hAgree⟩ := RieszLpDenseCore.exists_bounded_extension hr i j
  exact ⟨T,hNorm,hAgree,fun f ψ hψ hc=>tested_of_agreement hr
    (Real.HolderConjugate.conjExponent hr) i j T hAgree f hψ hc⟩

end EulerLean.Euler.RieszLpWeakPoisson
