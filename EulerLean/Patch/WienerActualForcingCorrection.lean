/-
The positive correction for the ACTUAL contour coefficient equation,
source PDF85--87. The exterior change is the literal high projection of
full area-normal Fourier coefficients minus the original disk forcing.
Local harmonic data identify the actual source series and derive its
weighted change bound. The exact source coefficient ODE is then split
into diagonal, nonlinear self, true exterior change and disk forcing,
including the genuine low-mode zeros.
For the SAME coefficient path and ORIGINAL weighted material centroid,
actual disk-force coefficient differentiability yields z=g+L^-1 f and
z'=Lz+N(g)+E(g)+L^-1 f'. The original coefficient jets and genuine moment
identity are explicit intermediate inputs, already simultaneous outputs
of MaterialCoefficientPatchRepresentation; forcing differentiability is
derived by MaterialDiskForcingTime. No final PDE, energy bound, endpoint
jet, cutoff-centroid substitution or uniform continuation is assumed.
-/
import EulerLean.Patch.MaterialDiskForcingTime
import EulerLean.Patch.RadialExteriorSeriesChange
import EulerLean.Patch.CircularForcingCorrection

noncomputable section
namespace EulerLean.Patch.WienerActualForcingCorrection
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)
local notation "E"=>Space ℤ

def disk (η:ℝ) (V:Plane→Plane) (b:Plane):ℤ→ℂ:=
  fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ))
def change {ρ:ℝ} (hρ:0≤ρ) (η:ℝ) (V:Plane→Plane) (b:Plane) (g:E):ℤ→ℂ:=
  ChartAreaNormalRemainder.highCoefficients
    (fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b
      (WienerAreaChartGeometry.radialCoefficients hρ g) θ:ℂ))-disk η V b)
def residual {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (V:Plane→Plane) (b:Plane) (g:E):ℤ→ℂ:=
  ChartAreaNormalRemainder.reducedCoefficients hρ ε g+change hρ η V b g

section Source
variable {ρ:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4)
variable (g:E) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
variable (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
variable {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
variable (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
variable (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
variable {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
variable (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4)
include hρmax hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR

theorem source_split (ε:ℝ) (m:ℤ):
    (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) g) m+
      ChartAreaNormalRemainder.reducedCoefficients hρ ε g m+
      WienerSourceNormalRate.forcing hρ η V b g m else 0)=
      diagonal ε (coefficients (weight ρ 1) g) m+residual hρ η ε V b g m+disk η V b m := by
  have hF:=RadialExteriorSeriesValue.actual_fourier_coefficients hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR m
  change _=WienerSourceNormalRate.forcing hρ η V b g m at hF
  have hfd:∀m:ℤ,|(m:ℝ)|<2→disk η V b m=0:=
    (DiskExteriorForcing.forcing_properties hS hV hdiv hcurl hR hball hA hη hηR hρmax).2.2.1
  by_cases hm:2≤|(m:ℝ)|
  · have hmem: m∈lowSetᶜ:=(mem_high_iff m).mpr hm
    simp only [if_pos hm,residual,change,ChartAreaNormalRemainder.highCoefficients,
      indicator_of_mem hmem,Pi.add_apply,Pi.sub_apply]
    rw [hF]
    simp only [disk]
    ring
  · have hmem:m∈lowSet:=by simpa only [←mem_high_iff m,mem_compl_iff,not_not] using hm
    have hgh:high g=g:=by simpa only [hgl,zero_add] using low_add_high g
    have hzero:=coefficients_high (weight ρ 1) g m
    rw [hgh,if_neg hm] at hzero
    have hn:m∉lowSetᶜ:=by simpa only [mem_compl_iff,not_not] using hmem
    simp only [if_neg hm,CircularMultiplier.diagonal,hzero,mul_zero,residual,change,
      ChartAreaNormalRemainder.reduced_low_zero hρ ε g m hmem,
      ChartAreaNormalRemainder.highCoefficients,indicator_of_notMem hn,
      Pi.add_apply,hfd m (lt_of_not_ge hm),add_zero]

theorem change_bound:
    Summable (fun m=>weight ρ 1 m*‖change hρ η V b g m‖) ∧
      wienerNorm ρ 1 (change hρ η V b g)≤
        (4*RadialExteriorSeriesChange.boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  have hh:=RadialExteriorSeriesChange.actual_fourier_change hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR
  have hp:=ChartAreaNormalRemainder.high_weighted ρ 1 hh.1
  exact ⟨hp.1,hp.2.trans hh.2⟩
end Source

theorem corrected_equation {ρ η ε t:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4) (hε:ε^2=1)
    {G:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hg:‖G t‖≤1/64) (hgl:low (G t)=0) (hgr:WienerReality.reality (G t)=G t)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (G t) m‖))
    {S:Set Plane} (hS:IsOpen S) (hV:DifferentiableOn ℝ (V (η^2*t)) S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*t)) x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*t)) x)=0)
    {R A:ℝ} (hR:0<R) (hball:Metric.closedBall (c t) R⊆S)
    (hA:∀x∈Metric.sphere (c t) R,‖fderiv ℝ (V (η^2*t)) x‖≤A)
    (hη:0<η) (hηR:η≤R/4)
    (hMoment:Integrable (fun x:Plane=>μ (η^2*t) x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ (η^2*t)=c t)
    (hG:∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (G s) m)
      (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (G t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (G t) m+
        WienerSourceNormalRate.forcing hρ η (V (η^2*t)) (c t) (G t) m else 0) t)
    (hf:∀m:ℤ,DifferentiableAt ℝ (fun s=>MaterialDiskForcingTime.forcing η V μ s m) t):
    ∀m:ℤ,HasDerivAt (fun s=>CircularForcingCorrection.state ε
      (coefficients (weight ρ 1) (G s)) (MaterialDiskForcingTime.forcing η V μ s) m)
      (diagonal ε (CircularForcingCorrection.state ε (coefficients (weight ρ 1) (G t))
        (MaterialDiskForcingTime.forcing η V μ t)) m+
        residual hρ η ε (V (η^2*t)) (c t) (G t) m+
        inverse ε (fun j=>deriv (fun s=>MaterialDiskForcingTime.forcing η V μ s j) t) m) t := by
  have he:MaterialDiskForcingTime.forcing η V μ t=disk η (V (η^2*t)) (c t):=by
    simp only [MaterialDiskForcingTime.forcing,DiskExteriorForcingTime.coefficients,hMoment.2,disk]
  have hd (m:ℤ):HasDerivAt (fun s=>coefficients (weight ρ 1) (G s) m)
      (diagonal ε (coefficients (weight ρ 1) (G t)) m+
        residual hρ η ε (V (η^2*t)) (c t) (G t) m+MaterialDiskForcingTime.forcing η V μ t m) t:=by
    rw [he,←source_split hρ hρmax (G t) hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR ε m]
    exact hG m
  have hlow:∀m:ℤ,|(m:ℝ)|<2→MaterialDiskForcingTime.forcing η V μ t m=0:=by
    rw [he]
    exact (DiskExteriorForcing.forcing_properties hS hV hdiv hcurl hR hball hA hη hηR hρmax).2.2.1
  exact CircularForcingCorrection.hasDerivAt_state hε hd (fun m=>(hf m).hasDerivAt) hlow

end EulerLean.Patch.WienerActualForcingCorrection
