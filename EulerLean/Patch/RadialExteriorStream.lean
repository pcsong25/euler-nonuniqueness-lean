/-
An actual compact C1 stream for the core-scaled local exterior velocity.
Only genuine spatial differentiability and zero divergence on the given
source neighborhood are required. The radial Poincare primitive has its
actual one-form derivative on the unit core ball of radius3. A fixed
smooth cutoff equals one on radius2, so its global C1 stream has Jgradient
equal to eta*V(b+eta*y) at every core point of norm less than2.
No exterior stream, gradient, extension or flux/tangency oracle is input.
-/
import EulerLean.Patch.RadialPhysicalFluxTangency
import EulerLean.Patch.ExteriorCoreScaling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace EulerLean.Patch.RadialExteriorStream
open Set Filter Metric MeasureTheory Euler LocalStreamFunction
open scoped Topology

theorem exists_compact_stream {W : Plane → Plane}
    (hW : DifferentiableOn ℝ W (ball (0:Plane) 3))
    (hdiv : ∀y∈ball (0:Plane) 3,LinearMap.trace ℝ Plane (fderiv ℝ W y).toLinearMap=0) :
    ∃P:Plane→ℝ,ContDiff ℝ 1 P ∧ HasCompactSupport P ∧
      ∀y:Plane,‖y‖<2 → perp (gradient P y)=W y := by
  let Ψ := LocalStreamFunction.stream W 0
  have hD (y:Plane) (hy:y∈ball (0:Plane) 3) : HasFDerivAt Ψ (formMap (W y)) y :=
    hasFDerivAt_stream (by norm_num : (0:ℝ)<3)
      (fun z hz => ((hW z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt) hdiv hy
  have hΨ (y:Plane) (hy:y∈ball (0:Plane) 3) : ContDiffAt ℝ 1 Ψ y := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n:=0)).mpr
    refine ⟨fun z=>formMap (W z),⟨ball (0:Plane) 3,isOpen_ball.mem_nhds hy,hD⟩,?_⟩
    exact contDiffAt_zero.mpr ⟨ball (0:Plane) 3,isOpen_ball.mem_nhds hy,
      formMap.continuous.comp_continuousOn hW.continuousOn⟩
  let χ : ContDiffBump (0:Plane) :=
    { rIn := 2
      rOut := 5/2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let P : Plane→ℝ := fun y=>χ y*Ψ y
  have hs : tsupport (χ:Plane→ℝ)⊆ball (0:Plane) 3 := by
    intro y hy
    rw [χ.tsupport_eq] at hy
    have hh := hy
    change dist y 0≤5/2 at hh
    change dist y 0<3
    linarith
  have hP : ContDiff ℝ 1 P := by
    have hχ : ContDiff ℝ 1 (χ:Plane→ℝ) := χ.contDiff
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy:y∈ball (0:Plane) 3
    · exact hχ.contDiffAt.mul (hΨ y hy)
    · have hzero : (χ:Plane→ℝ)=ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h=>hy (hs h))
      have he : P=ᶠ[𝓝 y] fun _=>0 := hzero.mono fun z hz=>by simp only [P,hz,Pi.zero_apply,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨P,hP,χ.hasCompactSupport.mul_right,?_⟩
  intro y hy
  have hy2 : y∈ball (0:Plane) 2 := by simpa only [mem_ball,dist_zero_right] using hy
  have he : P=ᶠ[𝓝 y] Ψ := by
    filter_upwards [isOpen_ball.mem_nhds hy2] with z hz
    have ho := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    exact show χ z*Ψ z=Ψ z by rw [ho,one_mul]
  have hy3 : y∈ball (0:Plane) 3 := lt_trans hy2 (by norm_num : (2:ℝ)<3)
  have hd := (hD y hy3).congr_of_eventuallyEq he
  rw [gradient,hd.fderiv]
  change perp ((InnerProductSpace.toDual ℝ Plane).symm ((InnerProductSpace.toDual ℝ Plane) (-perp (W y))))=W y
  rw [(InnerProductSpace.toDual ℝ Plane).symm_apply_apply,perp_neg,perp_perp,neg_neg]

theorem exists_core_stream {S : Set Plane} (hS : IsOpen S) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    ∃P:Plane→ℝ,ContDiff ℝ 1 P ∧ HasCompactSupport P ∧
      ∀y:Plane,‖y‖<2 → perp (gradient P y)=η • V (b+η • y) := by
  let W : Plane→Plane := fun y=>η • V (b+η • y)
  have hm (y:Plane) (hy:y∈ball (0:Plane) 3) : b+η • y∈S := by
    apply hball
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
    have hn : ‖y‖<3 := by simpa only [mem_ball,dist_zero_right] using hy
    nlinarith
  have hd (y:Plane) (hy:y∈ball (0:Plane) 3) :
      HasFDerivAt W (η^2 • fderiv ℝ V (b+η • y)) y := by
    exact ExteriorCoreScaling.hasFDerivAt_velocity η (fun _=>V) (fun _=>b) 0 y
      ((hV _ (hm y hy)).differentiableAt (hS.mem_nhds (hm y hy))).hasFDerivAt
  have hDW (y:Plane) (hy:y∈ball (0:Plane) 3) :
      LinearMap.trace ℝ Plane (fderiv ℝ W y).toLinearMap=0 := by
    rw [← PlanarDivCurl.divergenceMap_apply,(hd y hy).fderiv,map_smul,hdiv _ (hm y hy),smul_zero]
  exact exists_compact_stream (fun y hy=>(hd y hy).differentiableAt.differentiableWithinAt) hDW

theorem actual_mean_eq {R : ℝ→ℝ} (hR : Continuous R) (hsmall : ∀θ,R θ<2)
    {P : Plane→ℝ} (hP : ContDiff ℝ 1 P) {η : ℝ} {V : Plane→Plane} {b : Plane}
    (he : ∀y:Plane,‖y‖<2 → perp (gradient P y)=η • V (b+η • y)) :
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • (η • V (b+η • y))) volume ∧
      RadialCenteredStreamFlux.mean R P=
        ∫ y:Plane,RadialAreaCentroid.density R y • (η • V (b+η • y)) := by
  have hpoint (y:Plane) : RadialAreaCentroid.density R y • perp (gradient P y)=
      RadialAreaCentroid.density R y • (η • V (b+η • y)) := by
    by_cases hy:y∈RadialDomain.domain R
    · rw [he y (lt_trans hy (hsmall (Complex.arg y))) ]
    · simp only [RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul]
  refine ⟨(RadialCenteredStreamFlux.weighted_integrable hR hP).congr (Eventually.of_forall hpoint),?_⟩
  exact integral_congr_ae (Eventually.of_forall hpoint)

end EulerLean.Patch.RadialExteriorStream
