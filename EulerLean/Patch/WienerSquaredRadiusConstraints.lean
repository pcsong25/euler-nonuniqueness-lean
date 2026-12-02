/-
The literal squared-radius graph in source (3.14), PDF26/82--84.
The SAME selected area chart reconstructs a positive radius whose square
is 1+2H, and hence that radius is the actual nonnegative square root.
The zero mean and first angular moment follow from the proved physical
chart constraints. No radius identity or centeredness is supplied.
-/
import EulerLean.Patch.WienerAreaChartRegularity

noncomputable section
namespace EulerLean.Patch.WienerSquaredRadiusConstraints
open Set MeasureTheory Euler WeightedWienerSpace CircularMultiplier
open WienerAreaChart WienerAreaChartGeometry FourierReconstruction
open FourierReconstructionProduct FourierRadialConstraints WienerConvolution FourierAngularDerivative
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "E" => Space ℤ

theorem radius_squared {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64)
    (hReal:WienerReality.reality g=g) (θ:ℝ):
    (WienerRadialChart.radius hρ (coordinate hρ g) θ)^2=
      1+2*(angular (areaCoefficients hρ g) θ).re:=by
  let f:=radialCoefficients hρ g
  have hf:Summable (fun m=>‖f m‖):=
    WienerRadialChart.coefficient_summability hρ (coordinate hρ g)
  have hff:Summable (fun m=>‖convolution f f m‖):=(summable_norm_convolution hf hf).1
  have hHalf:Summable (fun m=>‖((1/2:ℂ) • convolution f f) m‖):=by
    simpa only [Pi.smul_apply,norm_smul] using hff.mul_left ‖(1/2:ℂ)‖
  have hArea:areaCoefficients hρ g=f+(1/2:ℂ) • convolution f f:=by
    rw [areaCoefficients_eq]
    rfl
  have hValue:angular (areaCoefficients hρ g) θ=
      angular f θ+(1/2:ℂ)*angular f θ*angular f θ:=by
    change reconstruct (areaCoefficients hρ g) (θ:𝕋)=_
    rw [hArea,reconstruct_add hf hHalf,reconstruct_smul hff,
      reconstruct_convolution hf hf]
    change angular f θ+(1/2:ℂ)*(angular f θ*angular f θ)=_
    ring
  have hRealValue:((angular f θ).re:ℂ)=angular f θ:=
    real_reconstruct hf (radial_reality hρ g hg hReal) (θ:𝕋)
  rw [←hRealValue] at hValue
  have hh:=congrArg Complex.re hValue
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re] at hh
  change (1+(angular f θ).re)^2=1+2*(angular (areaCoefficients hρ g) θ).re
  nlinarith only [hh]

theorem source_constraints {ρ:ℝ} (hρ:0≤ρ) (g:E) (hg:‖g‖≤1/64)
    (hHigh:WienerProjections.low g=0) (hReal:WienerReality.reality g=g):
    areaCoefficients hρ g 0=0 ∧ WienerProjections.high (area hρ (coordinate hρ g))=g ∧
      (∀θ:ℝ,WienerRadialChart.radius hρ (coordinate hρ g) θ=
        Real.sqrt (1+2*(angular (areaCoefficients hρ g) θ).re)) ∧
      (∫θ in 0..2*Real.pi,(WienerRadialChart.radius hρ (coordinate hρ g) θ)^3 • kernelCircle 1 θ)=0:=by
  refine ⟨area_zero hρ g hg hHigh,high_area hρ g hg hHigh,?_,?_⟩
  · intro θ
    rw [←radius_squared hρ g hg hReal θ]
    exact (Real.sqrt_sq (radius_positive hρ g hg θ).le).symm
  · let R:=WienerRadialChart.radius hρ (coordinate hρ g)
    have hR:Continuous R:=(contDiff_one_radius hρ g).continuous
    have hpos:∀θ,0<R θ:=radius_positive hρ g hg
    have hm: (∫y:Plane,RadialAreaCentroid.density R y • y)=0:=(centered hρ g hg hHigh hReal).2
    rw [RadialAreaCentroid.first_moment hR hpos] at hm
    have hScalar:(1/(3*Real.pi):ℝ)≠0:=by positivity
    have hZero:(∫θ in -Real.pi..Real.pi,(R θ)^3 • kernelCircle 1 θ)=0:=
      (smul_eq_zero.mp hm).resolve_left hScalar
    have hPer:Function.Periodic (fun θ=>(R θ)^3 • kernelCircle 1 θ) (2*Real.pi):=by
      intro θ
      change R (θ+2*Real.pi)^3 • kernelCircle 1 (θ+2*Real.pi)=R θ^3 • kernelCircle 1 θ
      rw [show R (θ+2*Real.pi)=R θ from periodic_radius hρ g θ]
      simp only [kernelCircle,Real.cos_add_two_pi,Real.sin_add_two_pi]
    have he:=hPer.intervalIntegral_add_eq 0 (-Real.pi)
    simp only [zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] at he
    exact he.trans hZero

end EulerLean.Patch.WienerSquaredRadiusConstraints
