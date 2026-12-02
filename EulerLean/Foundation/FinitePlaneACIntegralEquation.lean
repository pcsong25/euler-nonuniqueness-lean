import EulerLean.Euler.PlanarACIntegralEquation
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Genuine integrable rates and FTC for finite families of planar AC curves

Source PDF pp.60--61, the actual trajectory comparison prerequisite.
Real AC derivative integrability and genuine AE jets give actual scalar
rate L1. Fixed real-coordinate CLMs reconstruct planar rate integrability
BEFORE applying the existing vector FTC. The primary finite-Pi L1 theorem
and evaluation CLMs then give the true configuration integral equation.
No speed, integrability oracle, norm derivative or assigned jet is used.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.FinitePlaneACIntegralEquation
open Set Filter MeasureTheory
open scoped Topology

theorem scalar_integrable {a b : ℝ} (hab : a≤b) {f v : ℝ→ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), HasDerivAt f (v t) t) :
    Integrable v ((volume : Measure ℝ).restrict (Icc a b)) := by
  have he : deriv f =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] v := hd.mono (fun _ h => h.deriv)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf.intervalIntegrable_deriv).congr he

theorem plane_integrable {a b : ℝ} (hab : a≤b) {f v : ℝ→Plane}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), HasDerivAt f (v t) t) :
    Integrable v ((volume : Measure ℝ).restrict (Icc a b)) := by
  have hRe := scalar_integrable hab
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hf Complex.reCLM)
    (hd.mono (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht))
  have hIm := scalar_integrable hab
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hf Complex.imCLM)
    (hd.mono (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht))
  have hI := (Complex.ofRealCLM.integrable_comp hRe).add
    ((Complex.ofRealCLM.integrable_comp hIm).smul Complex.I)
  convert! hI using 1
  funext t
  change v t=((v t).re : ℂ)+Complex.I*((v t).im : ℂ)
  rw [mul_comm]
  exact (Complex.re_add_im (v t)).symm

theorem finite_properties {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a≤b)
    {f v : ℝ→ι→Plane} (hf : ∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) a b)
    (hd : ∀ i, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      HasDerivAt (fun s => f s i) (v t i) t) :
    Integrable v ((volume : Measure ℝ).restrict (Icc a b)) ∧
      ∀ t∈Icc a b, f t=f a+∫ s in a..t,v s := by
  have hI : Integrable v ((volume : Measure ℝ).restrict (Icc a b)) :=
    integrable_pi_iff.mpr (fun i => plane_integrable hab (hf i) (hd i))
  refine ⟨hI,?_⟩
  intro t ht
  have hSmall : IntervalIntegrable v volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hI.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  funext i
  have he := Euler.PlanarACIntegralEquation.eq_integral hab (hf i) (hI.eval i) (hd i) t ht
  have hComm := (ContinuousLinearMap.proj i : (ι→Plane)→L[ℝ]Plane).intervalIntegral_comp_comm hSmall
  change f t i=f a i+(∫ s in a..t,v s) i
  have hComm' : (∫ s in a..t,v s i)=(∫ s in a..t,v s) i := by
    simpa only [ContinuousLinearMap.proj_apply] using hComm
  exact he.trans (congrArg (fun z : Plane => f a i+z) hComm')

end EulerLean.FinitePlaneACIntegralEquation
