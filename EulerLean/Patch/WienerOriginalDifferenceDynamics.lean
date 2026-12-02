/-
Actual original-variable difference dynamics, source PDF87--88.
Two already-constructed source coefficient equations are subtracted in g,
without subtracting forcing corrections or differentiating a field difference.
The literal nonlinear arrays are those of the original exterior integrals.
Their equation is identified before deriving row continuity, genuine compact
interior integrability, and finite moving-radius dissipation from actual C1
coefficient paths. No difference equation, forcing-integrability certificate,
energy inequality, closed endpoint jet, dynamic proportional comparison or
uniform continuation is assumed or concluded.
-/
import EulerLean.Patch.WienerActualRhsDifference
import EulerLean.Patch.WienerMovingRadiusAC

noncomputable section
namespace EulerLean.Patch.WienerOriginalDifferenceDynamics
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier
open WienerActualRhsDifference
open scoped Topology
local notation "E"=>Space ℤ

def remainder {ρ:ℝ} (hρ:0≤ρ) (η ε:ℝ) (g h:ℝ→E) (b c:ℝ→Plane)
    (V W:ℝ→Plane→Plane) (t:ℝ):ℤ→ℂ:=
  nonlinear hρ η ε (V t) (b t) (g t)-nonlinear hρ η ε (W t) (c t) (h t)

section Source
variable {ρ η ε T R:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4) (hη:0<η) (hR:0<R) (hηR:η≤R/4)
variable {g h:ℝ→E} {b c:ℝ→Plane} {V W:ℝ→Plane→Plane} {S U:ℝ→Set Plane} {A B:ℝ→ℝ}
variable (hg:ContDiffOn ℝ 1 g (Ioo 0 T)) (hh:ContDiffOn ℝ 1 h (Ioo 0 T))
variable (hgs:∀t∈Ioo (0:ℝ) T,‖g t‖≤1/64) (hhs:∀t∈Ioo (0:ℝ) T,‖h t‖≤1/64)
variable (hgl:∀t∈Ioo (0:ℝ) T,WienerProjections.low (g t)=0)
variable (hhl:∀t∈Ioo (0:ℝ) T,WienerProjections.low (h t)=0)
variable (hgr:∀t∈Ioo (0:ℝ) T,WienerReality.reality (g t)=g t)
variable (hhr:∀t∈Ioo (0:ℝ) T,WienerReality.reality (h t)=h t)
variable (hg2:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖))
variable (hh2:∀t∈Ioo (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (h t) m‖))
variable (hS:∀t∈Ioo (0:ℝ) T,IsOpen (S t)) (hU:∀t∈Ioo (0:ℝ) T,IsOpen (U t))
variable (hV:∀t∈Ioo (0:ℝ) T,DifferentiableOn ℝ (V t) (S t))
variable (hW:∀t∈Ioo (0:ℝ) T,DifferentiableOn ℝ (W t) (U t))
variable (hdivV:∀t∈Ioo (0:ℝ) T,∀x∈S t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
variable (hcurlV:∀t∈Ioo (0:ℝ) T,∀x∈S t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
variable (hdivW:∀t∈Ioo (0:ℝ) T,∀x∈U t,PlanarDivCurl.divergenceMap (fderiv ℝ (W t) x)=0)
variable (hcurlW:∀t∈Ioo (0:ℝ) T,∀x∈U t,PlanarConvection.curlMap (fderiv ℝ (W t) x)=0)
variable (hballV:∀t∈Ioo (0:ℝ) T,closedBall (b t) R⊆S t)
variable (hballW:∀t∈Ioo (0:ℝ) T,closedBall (c t) R⊆U t)
variable (hA:∀t∈Ioo (0:ℝ) T,∀x∈sphere (b t) R,‖fderiv ℝ (V t) x‖≤A t)
variable (hB:∀t∈Ioo (0:ℝ) T,∀x∈sphere (c t) R,‖fderiv ℝ (W t) x‖≤B t)
variable (hODEg:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (g s) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ ε (g t) m+
    WienerSourceNormalRate.forcing hρ η (V t) (b t) (g t) m else 0) t)
variable (hODEh:∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (h s) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (h t)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ ε (h t) m+
    WienerSourceNormalRate.forcing hρ η (W t) (c t) (h t) m else 0) t)
include hg hh in
 theorem coefficient_ac {a d:ℝ} (hsub:uIcc a d⊆Ioo (0:ℝ) T) (m:ℤ):
    AbsolutelyContinuousOnInterval (fun s=>coefficients (weight ρ 1) (g s-h s) m) a d:=by
  have hx:ContDiffOn ℝ 1 (fun s=>coefficients (weight ρ 1) (g s-h s) m) (uIcc a d):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).contDiff.comp_contDiffOn ((hg.sub hh).mono hsub)
  exact hx.absolutelyContinuousOnInterval

include hρmax hη hR hηR hgs hhs hgl hhl hgr hhr hg2 hh2 hS hU hV hW hdivV hcurlV hdivW hcurlW
include hballV hballW hA hB hODEg hODEh

theorem actual_equation (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (m:ℤ):
    HasDerivAt (fun s=>coefficients (weight ρ 1) (g s-h s) m)
      (diagonal ε (coefficients (weight ρ 1) (g t-h t)) m+
        remainder hρ η ε g h b c V W t m) t:=by
  have hG:=source_identity hρ hρmax (g t) (hgs t ht) (hgl t ht) (hgr t ht) (hg2 t ht)
    (hS t ht) (hV t ht) (hdivV t ht) (hcurlV t ht) hR (hballV t ht) (hA t ht) hη hηR ε m
  have hH:=source_identity hρ hρmax (h t) (hhs t ht) (hhl t ht) (hhr t ht) (hh2 t ht)
    (hU t ht) (hW t ht) (hdivW t ht) (hcurlW t ht) hR (hballW t ht) (hB t ht) hη hηR ε m
  have hD:=(hODEg t ht m).sub (hODEh t ht m)
  rw [hG,hH] at hD
  convert! hD using 1
  · funext s
    rw [WienerTimeFourierLimit.coefficients_sub]
    rfl
  · simp only [remainder,Pi.sub_apply,WienerTimeFourierLimit.coefficients_sub,CircularMultiplier.diagonal]
    ring

include hg hh in
 theorem remainder_continuous (m:ℤ):
    ContinuousOn (fun t=>remainder hρ η ε g h b c V W t m) (Ioo 0 T):=by
  let x:ℝ→ℂ:=fun t=>coefficients (weight ρ 1) (g t-h t) m
  have hx:ContDiffOn ℝ 1 x (Ioo 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).contDiff.comp_contDiffOn (hg.sub hh)
  have hc:ContinuousOn (fun t=>deriv x t-frequency ε m*x t) (Ioo 0 T):=
    (hx.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).sub (continuousOn_const.mul hx.continuousOn)
  apply hc.congr
  intro t ht
  have hEq:=actual_equation hρ hρmax hη hR hηR hgs hhs hgl hhl hgr hhr hg2 hh2
    hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh t ht m
  symm
  change deriv x t-frequency ε m*x t=_
  rw [hEq.deriv]
  simp only [CircularMultiplier.diagonal,x,add_sub_cancel_left]

include hg hh in
 theorem integrated_dissipation (q:Finset ℤ) (hhigh:∀m∈q,2≤|(m:ℝ)|)
    {a d ρ₀ v:ℝ} (had:a≤d) (hv:0≤v) (hsub:uIcc a d⊆Ioo (0:ℝ) T):
    WienerMovingRadiusRate.energy q (ρ₀-v*d) (coefficients (weight ρ 1) (g d-h d))+
      ((2/3:ℝ)*v)*(∫t in a..d,∑m∈q,weight (ρ₀-v*t) 2 m*‖coefficients (weight ρ 1) (g t-h t) m‖)≤
    WienerMovingRadiusRate.energy q (ρ₀-v*a) (coefficients (weight ρ 1) (g a-h a))+
      ∫t in a..d,WienerMovingRadiusRate.energy q (ρ₀-v*t) (remainder hρ η ε g h b c V W t):=by
  have hF:IntervalIntegrable (fun t=>WienerMovingRadiusRate.energy q (ρ₀-v*t)
      (remainder hρ η ε g h b c V W t)) volume a d:=by
    have hc:ContinuousOn (fun t=>WienerMovingRadiusRate.energy q (ρ₀-v*t)
        (remainder hρ η ε g h b c V W t)) (uIcc a d):=by
      apply continuousOn_finsetSum
      intro m hm
      have hw:Continuous (fun t:ℝ=>weight (ρ₀-v*t) 1 m):=by
        unfold weight
        fun_prop
      have hr:=remainder_continuous hρ hρmax hη hR hηR hg hh hgs hhs hgl hhl hgr hhr hg2 hh2
        hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh m
      exact hw.continuousOn.mul (hr.mono hsub).norm
    exact hc.intervalIntegrable
  apply WienerMovingRadiusAC.integrated_dissipation
    (ω:=fun m=>-ε*((m:ℝ)-(m.sign:ℝ))) q hhigh had hv
    (fun m _=>coefficient_ac hg hh hsub m) ?_ hF
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  intro m hm
  have htT:t∈Ioo (0:ℝ) T:=hsub (by simpa only [uIcc_of_le had] using Ioo_subset_Icc_self ht)
  have hD:=actual_equation hρ hρmax hη hR hηR hgs hhs hgl hhl hgr hhr hg2 hh2
    hS hU hV hW hdivV hcurlV hdivW hcurlW hballV hballW hA hB hODEg hODEh t htT m
  have hFreq:frequency ε m=Complex.I*((-ε*((m:ℝ)-(m.sign:ℝ)):ℝ):ℂ):=by
    simp only [frequency,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
    ring
  simpa only [CircularMultiplier.diagonal,hFreq] using hD

end Source
end EulerLean.Patch.WienerOriginalDifferenceDynamics
