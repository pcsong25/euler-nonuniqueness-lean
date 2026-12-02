import EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
import EulerLean.Patch.HierarchyNthSourceGradientClock

/-! Actual eight-variance cap on the provisional stopped family.
The quiet strict 8C bound and the triggered working 8C stop give a strict
16C bound, with the SAME physical time and original tags. This is only
an upper-bound consequence of existing QuietData and the explicit stop;
it does not discharge that stop or assert new integrability/12C growth.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedProvisionalVarianceFactor
open Set Euler CorrectedEnergyStatic QuietHierarchyEulerParameterFamily Vortex
open HierarchyQuietSelectedTriggeredInitializationC1

theorem variance_factor_lt {q L B δ rn C:ℝ} {N:ℕ} {hq0:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq0
      (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N} {u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet:QuietData q L B δ rn C N eQ p)
    (ψ:ℝ) (n:Fin (N+1)) (t:ℝ) (ht:t∈Icc (0:ℝ) 1)
    (hTrigger:(∑i:Fin 4,variance
      (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ n i t))≤
        8*C*(Scales.a q L n)^2) :
    HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>QuietHierarchyInitialCarrier.tag eQ p n i t)
      (fun i=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ n i t)<16*C:=by
  have hQuietVariance: (∑i:Fin 4,variance
      (QuietHierarchyInitialCarrier.tag eQ p n i t))<8*C*(Scales.a q L n)^2:=
    (hQuiet.2.2.2.2.2.2.2.2.2.2 t ht n).2.2.2
  unfold HierarchyNthSourceGradientClock.varianceFactor
  apply (div_lt_iff₀ (sq_pos_of_pos (Scales.a_pos q L n))).mpr
  nlinarith only [hQuietVariance,hTrigger]

end EulerLean.Patch.SelectedProvisionalVarianceFactor
