import EulerLean.Patch.MaterialRestartStoppedEnergyC1
import EulerLean.Patch.MaterialInitialStateContinuityC1
import EulerLean.Foundation.ContinuousSupportStop

/-!
# Actual inherited corrected-value bootstrap with first time regularity

Source PDF p.87. Genuine no-gap initial corrected norm continuity precedes
actual first contact. The SAME original data are restricted to that
physical eta² prefix, including compact scalar spatial slices/support,
closed gradient/Hessian and V continuity, and original graph identity.
Proved stopped energy retains the ACTUAL corrected initial value and
excludes contact using its original budget. Only afterward whole-interval
stopped energy gives full dissipation and every closed energy increment.
No raw initial-J triangle replacement, age or K reset, endpoint exterior
jet, joint temporal infinity, assigned energy or continuation is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialInheritedBootstrapC1
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier MaterialCorrectedDynamics
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hρmax:ρ≤1/4) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hgD:ContDiffOn ℝ 1 g (Ioo 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable (hg2:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖))
variable {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
variable (hsPe:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,Pe (τ,x)=0)
variable (hPe:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
variable (hGPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hHPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s)
variable (hID:∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c τ)
variable {V:ℝ→Plane→Plane}
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
variable (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
variable (hODE:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>coefficients (weight ρ 1) (g t) m)
  (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
    ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
    WienerSourceNormalRate.forcing hρ.le η (V (η^2*s)) (c s) (g s) m else 0) s)
include hA0 hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
include hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hODE

theorem source_bootstrap {κ vloc B K Λ:ℝ} (hκ:κ≤1/4) (hvloc:0≤vloc)
    (hSpeed:vloc<Λ*η^2) (hKn:0≤K)
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-vloc*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawCap:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1
      (coefficients (weight ρ 1) (g s))≤1/1024)
    (hGrowth:∀s∈Icc (0:ℝ) T,wienerNorm (κ-vloc*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s)
    (hΛ:3*WienerMaterialResidualTame.boundConstant A M*(K+1)≤Λ)
    (hrange:∀s∈Icc (0:ℝ) T,0≤κ-(Λ*η^2)*s ∧ρ≤κ-vloc*s)
    (hBudget:wienerNorm κ 1 (state ρ η ε g V μ 0)+
      WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*T<K*η^2):
    (∀s∈Icc (0:ℝ) T,wienerNorm (κ-(Λ*η^2)*s) 1 (state ρ η ε g V μ s)<K*η^2) ∧
    IntervalIntegrable (fun s=>wienerNorm (κ-(Λ*η^2)*s) 2 (state ρ η ε g V μ s)) volume 0 T ∧
    ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
      wienerNorm (κ-(Λ*η^2)*b) 1 (state ρ η ε g V μ b)+
        (Λ/3)*η^2*(∫s in a..b,wienerNorm (κ-(Λ*η^2)*s) 2 (state ρ η ε g V μ s))≤
      wienerNorm (κ-(Λ*η^2)*a) 1 (state ρ η ε g V μ a)+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a) ∧
      wienerNorm (κ-(Λ*η^2)*b) 1 (state ρ η ε g V μ b)≤
      wienerNorm (κ-(Λ*η^2)*a) 1 (state ρ η ε g V μ a)+
        WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4*(b-a):=by
  let Q:ℝ→ℝ:=fun s=>wienerNorm (κ-(Λ*η^2)*s) 1 (state ρ η ε g V μ s)
  let L:ℝ:=WienerMaterialResidualTame.boundConstant A M*(K+1)*η^4
  have hC0:0≤WienerMaterialResidualTame.boundConstant A M:=
    zero_le_one.trans (WienerMaterialResidualTame.one_le_boundConstant hA0 hM)
  have hL:0≤L:=by dsimp only [L];positivity
  have hCont:=MaterialInitialStateContinuityC1.source_continuity hρ hT hη hε hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat
    hA0 hκ hvloc hSpeed hRawSum hRawCap hGrowth
  have hQ0:Q 0<K*η^2:=by
    have hp:0≤L*T:=mul_nonneg hL hT.le
    dsimp only [Q]
    simp only [mul_zero,sub_zero]
    change wienerNorm κ 1 (state ρ η ε g V μ 0)+L*T<K*η^2 at hBudget
    linarith only [hBudget,hp]
  have hSmall:∀s∈Icc (0:ℝ) T,Q s<K*η^2:=by
    intro t ht
    by_contra hn
    obtain ⟨S,hS,hContact,hPast⟩:=ContinuousSupportStop.exists_first_contact hT.le hCont.2 hQ0
      ⟨t,ht,le_of_not_gt hn⟩
    have hIcc:Icc (0:ℝ) S⊆Icc 0 T:=Icc_subset_Icc le_rfl hS.2
    have hIoo:Ioo (0:ℝ) S⊆Ioo 0 T:=Ioo_subset_Ioo le_rfl hS.2
    have hPhysical:η^2*S≤η^2*T:=mul_le_mul_of_nonneg_left hS.2 (sq_nonneg η)
    have hStop:∀s∈Icc (0:ℝ) S,Q s≤K*η^2:=by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt|heq
      · exact (hPast s ⟨hs.1,hlt⟩).le
      · simpa only [heq] using hContact.le
    have hPIcc:Icc (0:ℝ) (η^2*S)⊆Icc 0 (η^2*T):=Icc_subset_Icc le_rfl hPhysical
    have hPIoo:Ioo (0:ℝ) (η^2*S)⊆Ioo 0 (η^2*T):=Ioo_subset_Ioo le_rfl hPhysical
    have hProd:Icc (0:ℝ) (η^2*S) ×ˢ (univ:Set Plane)⊆Icc 0 (η^2*T) ×ˢ univ:=
      Set.prod_mono_left hPIcc
    have hEnergy:=MaterialRestartStoppedEnergyC1.source_energy hρ hρmax hS.1 hη hε
      (hg.mono hIcc) (hgD.mono hIoo) (hc.mono hIcc)
      (fun s hs=>hsmall s (hIcc hs)) (fun s hs=>hReal s (hIcc hs))
      (fun s hs=>hHigh s (hIcc hs)) (fun s hs=>hg2 s (hIcc hs)) hK
      (fun τ hτ=>hsPe τ (hPIcc hτ)) (fun τ hτ=>hPe τ (hPIcc hτ))
      (hGPe.mono hProd) (hHPe.mono hProd)
      (fun s hs=>hCD s (hIoo hs)) (fun τ hτ=>hID τ (hPIcc hτ))
      hU (hVC.mono hProd) hV hG hDiv hCurl hA0 hR hηR hM
      (fun τ hτ=>hTube τ (hPIoo hτ))
      (fun τ hτ=>hA τ (hPIoo hτ))
      (fun τ hτ=>hMat τ (hPIoo hτ))
      (fun s hs=>hODE s (hIoo hs)) hκ hvloc hSpeed hKn
      (fun s hs=>hRawSum s (hIcc hs)) (fun s hs=>hRawCap s (hIcc hs))
      (fun s hs=>hGrowth s (hIcc hs)) hStop hΛ (fun s hs=>hrange s (hIcc hs))
    have hGrowthS:Q S≤Q 0+L*S:=by
      simpa only [Q,L,mul_zero,sub_zero] using
        (hEnergy.2.2.2 0 ⟨le_rfl,hS.1.le⟩ S ⟨hS.1.le,le_rfl⟩).2
    have hTime:=mul_le_mul_of_nonneg_left hS.2 hL
    have hBudgetQ:Q 0+L*T<K*η^2:=by simpa only [Q,L,mul_zero,sub_zero] using hBudget
    linarith only [hContact,hGrowthS,hTime,hBudgetQ]
  have hEnergy:=MaterialRestartStoppedEnergyC1.source_energy hρ hρmax hT hη hε hg hgD hc hsmall hReal hHigh hg2
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hA0 hR hηR hM hTube hA hMat hODE
    hκ hvloc hSpeed hKn hRawSum hRawCap hGrowth (fun s hs=>(hSmall s hs).le) hΛ hrange
  exact ⟨hSmall,hEnergy.2.2.1,hEnergy.2.2.2⟩

end Source
end EulerLean.Patch.MaterialInheritedBootstrapC1
