import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Joint continuity of derivatives of actual holomorphic families

A jointly continuous family on a COMMON open spatial domain, with each
member complex differentiable there, has jointly continuous actual
spatial derivatives of EVERY order. The parameter space is arbitrary
topological: no parameter derivative or higher joint smoothness is used.

Joint continuity gives locally uniform convergence along the actual
parameter-neighborhood filter. PRIMARY locally uniform convergence of
holomorphic derivatives and moving-point uniformity then give the first
joint derivative continuity; induction gives every order. Fixed scalar
restriction and the primary multilinear equivalence give the literal
REAL iterated Frechet derivatives, with no assigned jets or Cauchy norms.

For source PDF pp.30--32, this is a regularity prerequisite for the mixed
material/spatial identity (4.5). The common-domain holomorphy and joint
continuity of the actual coefficient family must be derived by callers.
No temporal derivative, endpoint jet, all-order material bound or joint
time C-infinity is asserted here. No private library import is added.
-/

noncomputable section
namespace EulerLean.HolomorphicFamilyContinuity
open Set Filter
open scoped Topology Uniformity

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E]

/-- Local uniformity controls genuinely moving spatial evaluation points. -/
theorem continuousOn_deriv {U : Set ℂ} (hU : IsOpen U) {f : P → ℂ → E}
    (hC : ContinuousOn (fun p : P × ℂ => f p.1 p.2) (univ ×ˢ U))
    (hHol : ∀ p, DifferentiableOn ℂ (f p) U) :
    ContinuousOn (fun p : P × ℂ => deriv (f p.1) p.2) (univ ×ˢ U) := by
  have hLoc (p : P) : TendstoLocallyUniformlyOn f (f p) (𝓝 p) U := by
    rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hJ : ContinuousAt (fun q : P × ℂ => f q.1 q.2) (p,z) :=
      hC.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _,hz⟩)
    have hFixed : Tendsto (fun q : P × ℂ => f p q.2) (𝓝 (p,z)) (𝓝 (f p z)) :=
      hJ.tendsto.comp (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt.tendsto)
    simpa only [nhds_prod_eq] using
      (hFixed.prodMk_nhds hJ.tendsto).mono_right (nhds_le_uniformity (f p z))
  rintro ⟨p,z⟩ hp
  have hDeriv := (hLoc p).deriv (Eventually.of_forall hHol) hU
  have hPair := (hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hDeriv) z hp.2
  have hFixed : Tendsto (fun q : P × ℂ => deriv (f p) q.2)
      (𝓝 (p,z)) (𝓝 (deriv (f p) z)) :=
    (((hHol p).deriv hU).continuousOn.continuousAt (hU.mem_nhds hp.2)).tendsto.comp
      continuous_snd.continuousAt.tendsto
  rw [nhds_prod_eq] at hFixed
  have hJoint : ContinuousAt (fun q : P × ℂ => deriv (f q.1) q.2) (p,z) := by
    simpa only [ContinuousAt,nhds_prod_eq,Function.comp_def] using hFixed.congr_uniformity hPair
  exact hJoint.continuousWithinAt

/-- All actual complex derivative orders remain jointly continuous. -/
theorem continuousOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : P → ℂ → E}
    (hC : ContinuousOn (fun p : P × ℂ => f p.1 p.2) (univ ×ˢ U))
    (hHol : ∀ p, DifferentiableOn ℂ (f p) U) (n : ℕ) :
    ContinuousOn (fun p : P × ℂ => iteratedDeriv n (f p.1) p.2) (univ ×ˢ U) := by
  have hAll (m : ℕ) :
      ContinuousOn (fun p : P × ℂ => iteratedDeriv m (f p.1) p.2) (univ ×ˢ U) ∧
      ∀ p, DifferentiableOn ℂ (iteratedDeriv m (f p)) U := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using And.intro hC hHol
    | succ m ih =>
      simpa only [iteratedDeriv_succ] using And.intro
        (continuousOn_deriv hU ih.1 ih.2) (fun p => (ih.2 p).deriv hU)
  exact (hAll n).1

/-- The literal real iterated Frechet derivatives have the same joint continuity. -/
theorem continuousOn_iteratedFDeriv_real [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {U : Set ℂ} (hU : IsOpen U) {f : P → ℂ → E}
    (hC : ContinuousOn (fun p : P × ℂ => f p.1 p.2) (univ ×ˢ U))
    (hHol : ∀ p, DifferentiableOn ℂ (f p) U) (n : ℕ) :
    ContinuousOn (fun p : P × ℂ => iteratedFDeriv ℝ n (f p.1) p.2) (univ ×ˢ U) := by
  have hComplex := (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin n) E).continuous.comp_continuousOn
    (continuousOn_iteratedDeriv hU hC hHol n)
  have hReal := (ContinuousMultilinearMap.restrictScalarsₗᵢ ℝ).continuous.comp_continuousOn hComplex
  apply hReal.congr
  intro p hp
  have hFn : ContDiffAt ℂ (n : ℕ∞) (f p.1) p.2 :=
    ((hHol p.1).contDiffOn hU).contDiffAt (hU.mem_nhds hp.2)
  change iteratedFDeriv ℝ n (f p.1) p.2 =
    ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin n) E) (iteratedDeriv n (f p.1) p.2)).restrictScalars ℝ
  rw [←hFn.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  change (iteratedFDeriv ℂ n (f p.1) p.2).restrictScalars ℝ =
    ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin n) E) (iteratedDeriv n (f p.1) p.2)).restrictScalars ℝ
  congr 1
  exact congrFun (iteratedFDeriv_eq_equiv_comp (𝕜 := ℂ) (n := n) (f := f p.1)) p.2

end EulerLean.HolomorphicFamilyContinuity
