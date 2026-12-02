/-
True initial/terminal dissipation integrability from INTERIOR absorbed
energy, source PDF87. A positive dissipation coefficient and an actual
uniform norm bound control all nonnegative interior integrals. PRIMARY
bounded improper-interval integral calculus then proves genuine full
interval integrability; it is never assumed at the initial analytic strip.
Only afterward may continuous integral primitives extend the energy to
both endpoints. This is scalar calculus, not an incoming PDE energy law.
-/
import EulerLean.Foundation.EndpointIntegratedEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace EulerLean.InteriorDissipationIntegrability
open Set Filter MeasureTheory
open scoped Topology

section Source
variable {Q D:ℝ→ℝ} {T d L M:ℝ} (hT:0≤T) (hd:0<d) (hL:0≤L)
variable (hDI:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→IntervalIntegrable D volume a b)
variable (hD:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),0≤D t)
variable (hQ0:∀t∈Ioo (0:ℝ) T,0≤Q t) (hQM:∀t∈Ioo (0:ℝ) T,Q t≤M)
variable (hEnergy:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→
  Q b+d*(∫t in a..b,D t)≤Q a+L*(b-a))
include hT hd hL hDI hD hQ0 hQM hEnergy

theorem intervalIntegrable:IntervalIntegrable D volume 0 T:=by
  by_cases hz:T=0
  · subst T;exact IntervalIntegrable.refl
  have hTp:0<T:=lt_of_le_of_ne hT (Ne.symm hz)
  let e:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have he:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hepos (n:ℕ):0<e n:=by dsimp only [e];positivity
  have hele (n:ℕ):e n≤1:=by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
    have hn:0≤(n:ℝ):=Nat.cast_nonneg n
    linarith
  let a:ℕ→ℝ:=fun n=>(T/3)*e n
  let b:ℕ→ℝ:=fun n=>T-a n
  have haPos (n:ℕ):0<a n:=mul_pos (by positivity) (hepos n)
  have haCap (n:ℕ):a n≤T/3:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hele n) (by positivity : (0:ℝ)≤T/3)
  have hbPos (n:ℕ):0<b n:=by dsimp only [b];linarith only [haCap n,hTp]
  have hbLt (n:ℕ):b n<T:=by dsimp only [b];linarith only [haPos n]
  have hab (n:ℕ):a n≤b n:=by dsimp only [b];linarith only [haCap n,hTp]
  have haMem (n:ℕ):a n∈Ioo (0:ℝ) T:=⟨haPos n,(hab n).trans_lt (hbLt n)⟩
  have hbMem (n:ℕ):b n∈Ioo (0:ℝ) T:=⟨hbPos n,hbLt n⟩
  have hBound (n:ℕ):(∫t in Ioc (a n) (b n),‖D t‖)≤(M+L*T)/d:=by
    have hsub:Ioc (a n) (b n)⊆Ioo (0:ℝ) T:=fun t ht=>
      ⟨(haMem n).1.trans ht.1,ht.2.trans_lt (hbMem n).2⟩
    have hm:(volume:Measure ℝ).restrict (Ioc (a n) (b n))≤volume.restrict (Ioo 0 T):=
      Measure.restrict_mono hsub le_rfl
    have hNorm:(fun t=>‖D t‖)=ᵐ[(volume:Measure ℝ).restrict (Ioc (a n) (b n))] D:=
      (hD.filter_mono (ae_mono hm)).mono (fun t ht=>Real.norm_of_nonneg ht)
    rw [integral_congr_ae hNorm,←intervalIntegral.integral_of_le (hab n)]
    apply (le_div_iff₀ hd).mpr
    have hh:=hEnergy _ (haMem n) _ (hbMem n) (hab n)
    have hB:b n-a n≤T:=by dsimp only [b];linarith only [haPos n]
    have hScale:=mul_le_mul_of_nonneg_left hB hL
    nlinarith only [hh,hQ0 _ (hbMem n),hQM _ (haMem n),hScale]
  have haLimit:Tendsto a atTop (𝓝 0):=by simpa only [mul_zero] using he.const_mul (T/3)
  have hbLimit:Tendsto b atTop (𝓝 T):=by simpa only [sub_zero] using tendsto_const_nhds.sub haLimit
  have hGlobal:IntegrableOn D (Ioc 0 T) volume:=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (fun n=>(hDI _ (haMem n) _ (hbMem n) (hab n)).1)
      haLimit hbLimit (Eventually.of_forall hBound)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hGlobal

theorem closed_energy (hQ:ContinuousOn Q (Icc 0 T)):
    IntervalIntegrable D volume 0 T ∧
      ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
        Q b+d*(∫t in a..b,D t)≤Q a+L*(b-a):=by
  have hI:=intervalIntegrable hT hd hL hDI hD hQ0 hQM hEnergy
  have hExt:=EndpointIntegratedEnergy.extend hT hQ hI (intervalIntegrable_const (c:=L)) (fun a ha b hb hab=>by
    have hh:=hEnergy a ha b hb hab
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) L] using hh)
  refine ⟨hI,?_⟩
  intro a ha b hb
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) L] using hExt a ha b hb

end Source
end EulerLean.InteriorDissipationIntegrability
