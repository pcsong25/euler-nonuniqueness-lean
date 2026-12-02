import EulerLean.Patch.BootstrapUnweightedReceiverCaps
import EulerLean.Patch.ReceiverFineUnweightedIntegral

/-! Unweighted integration of the three actual signed rows; the stable entrance decays
at rate λ/2 while both neutral rows retain their full integration length. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUnweightedFineGreen
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeComparison
open SourceNormalizationJetsC1 ReceiverFineWeightedIntegral ReceiverMaterialSupremum
open BootstrapReceiverComponentCaps BootstrapWeightedTriangularForces
open private neutral_bound stable_bound from EulerLean.Patch.ReceiverFineUnweightedIntegral

def source (q L:ℝ) (n:ℕ) (S Mr:ℝ) (v:Components) : ℝ :=
  budget q L n S Mr v+16*Mr*epsilon q L n*(1+S)^4

theorem rows {q L te S Mr Ccol:ℝ} {n N:ℕ} {v:Components} (hS:0≤S) (hMr:0≤Mr)
    (hε:0≤epsilon q L n) (hδ:0≤loss q L n S)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Phases n)
    (hi:IntegralData q L te S n N Ω μ Φ)
    (floor:∀s∈Icc (0:ℝ) S,lambda/2≤ -stableCoefficient q L te n μ Φ s)
    (prices:∀s∈Ioo (0:ℝ) S,let Q:=16*Mr*epsilon q L n*(1+s)^4
      let M:=budget q L n S Mr v
      |actionForce q L te n N Ω μ Φ s|≤M+Q ∧ |stableForce q L te n N Ω μ Φ s|≤M+Q ∧
      |phaseForce q L te n N Ω μ Φ s|≤Ccol*shape v+M+Q) :
    let D:=actualDifference q L te n μ Φ
    let R:=source q L n S Mr v
    ∀s∈Icc (0:ℝ) S,|(D s).1.1|≤|(D 0).1.1|+s*R ∧
      |(D s).1.2.2|≤Real.exp (-(lambda/2)*s)*|(D 0).1.2.2|+R/(lambda/2) ∧
      |(D s).2.1|≤|(D 0).2.1|+s*(Ccol*shape v+R) := by
  let M:=budget q L n S Mr v
  let R:=source q L n S Mr v
  let d:=actualDifference q L te n μ Φ
  let b:=stableCoefficient q L te n μ Φ
  let A:=fun s=>(d s).1.1
  let V:=fun s=>(d s).1.2.2
  let P:=fun s=>(d s).2.1
  let FA:=actionForce q L te n N Ω μ Φ
  let FV:=stableForce q L te n N Ω μ Φ
  let FP:=phaseForce q L te n N Ω μ Φ
  have hl:0<lambda/2:=half_pos lambda_pos
  have hv:0≤total v:=by dsimp only [total,shape];positivity
  have he:0≤BootstrapQuietOffsetGrowth.coefficient:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hM:0≤M:=by dsimp only [M,budget];positivity
  have hR:0≤R:=add_nonneg hM (mul_nonneg (by positivity) (by positivity))
  obtain ⟨_,_,_,hBI,hAI,hVI,hPI,_,hInt⟩:=hi
  have caps:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      |FA s|≤R ∧ |FV s|≤R ∧ |FP s|≤Ccol*shape v+R:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with s hs
    have hQ:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hs.1]:(0:ℝ)≤1+s)
      (add_le_add le_rfl hs.2.le) 4) (by positivity:(0:ℝ)≤16*Mr*epsilon q L n)
    have hprice:=prices s hs
    refine ⟨hprice.1.trans (add_le_add le_rfl hQ),hprice.2.1.trans (add_le_add le_rfl hQ),?_⟩
    exact hprice.2.2.trans ((add_le_add le_rfl hQ).trans_eq (add_assoc _ _ _))
  have hD:∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),b s≤ -(lambda/2):=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>by
      have hh:lambda/2≤ -b s:=floor s (Ioo_subset_Icc_self hs)
      linarith only [hh])
  have act:=neutral_bound (x:=A) hS hAI (fun s hs=>(hInt s hs).1) (caps.mono (fun _ h=>h.1))
  have stab:=stable_bound (x:=V) hS hl hR hBI hVI hD (fun s hs=>(hInt s hs).2.2) (caps.mono (fun _ h=>h.2.1))
  have pha:=neutral_bound (x:=P) hS hPI (fun s hs=>(hInt s hs).2.1) (caps.mono (fun _ h=>h.2.2))
  exact fun s hs=>⟨act s hs,stab s hs,pha s hs⟩

end EulerLean.Patch.BootstrapUnweightedFineGreen
