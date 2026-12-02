import EulerLean.Patch.TwoCenterMaterialGradientDifference
import EulerLean.Foundation.KernelSecondDifference

/-!
# Actual neutral companion point field and its ambient spatial jets

Source PDF42, the companion field underlying (5.6). The literal field is
K(x-(m+d/2))-K(x-(m-d/2)), with positive and negative pole labels retained.
BOTH actual pole distances are at least r>0. Genuine kernel derivatives
first give the ambient field derivative. Equality of that actual derivative
with the gradient difference holds on an honestly proved neighborhood;
only THEN is the actual second field derivative identified.

Exact existing endpoint reciprocal estimates yield spatial orders
norm(d)/r^2, 2*norm(d)/r^3 and 6*norm(d)/r^4. These bounds require no
unproved clearance of an intervening segment, since the reciprocal
identities already hold from the two endpoint gaps. The full actual
nested continuous-linear-map operator norms are used.

Reuse search found the genuine GeneralPairs field COMPARISONS already
proved in NeighborComparison.vectorRate_comparison and
NeighborMidpointComparison.provisional_midpoint_velocity_comparison.
Those cubic-vector/quartic-midpoint estimates are not reproved here.
This leaf supplies the previously absent literal companion ambient jet
interface. It assumes no derivative cap, Lipschitz certificate, density,
ODE, isolated orbit, phase, time law or outgoing geometry conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NeutralPairPointField
open Set Filter KernelGradient KernelSecondOperator
open scoped Topology

/-- The literal unit-circulation neutral companion point field. -/
def field (m d x:Plane):Plane:=kernel (x-(m+d/2))-kernel (x-(m-d/2))

/-- Actual off-pole ambient derivatives and all three neutral decay orders. -/
theorem properties (m d x:Plane) {r:ℝ} (hr:0<r)
    (hp:r≤‖x-(m+d/2)‖) (hm:r≤‖x-(m-d/2)‖):
    ContDiffAt ℝ (⊤:ℕ∞) (field m d) x ∧
    HasFDerivAt (field m d)
      (KernelGradient.gradient (x-(m+d/2))-KernelGradient.gradient (x-(m-d/2))) x ∧
    HasFDerivAt (fderiv ℝ (field m d))
      (secondOperator (x-(m+d/2))-secondOperator (x-(m-d/2))) x ∧
    ‖field m d x‖≤‖d‖/r^2 ∧
    ‖fderiv ℝ (field m d) x‖≤(2/r^3)*‖d‖ ∧
    ‖fderiv ℝ (fderiv ℝ (field m d)) x‖≤(6/r^4)*‖d‖:=by
  let p:=m+d/2
  let q:=m-d/2
  have hxp:x-p≠0:=norm_pos_iff.mp (hr.trans_le hp)
  have hxq:x-q≠0:=norm_pos_iff.mp (hr.trans_le hm)
  have hFirst (z:Plane) (hzp:z-p≠0) (hzq:z-q≠0):
      HasFDerivAt (field m d) (KernelGradient.gradient (z-p)-KernelGradient.gradient (z-q)) z:=by
    convert! ((hasFDerivAt_kernel hzp).comp z ((hasFDerivAt_id z).sub_const p)).sub
      ((hasFDerivAt_kernel hzq).comp z ((hasFDerivAt_id z).sub_const q)) using 1
  have hD:=hFirst x hxp hxq
  have hG:HasFDerivAt (fun z:Plane=>KernelGradient.gradient (z-p)-KernelGradient.gradient (z-q))
      (secondOperator (x-p)-secondOperator (x-q)) x:=by
    convert! ((hasFDerivAt_gradient hxp).comp x ((hasFDerivAt_id x).sub_const p)).sub
      ((hasFDerivAt_gradient hxq).comp x ((hasFDerivAt_id x).sub_const q)) using 1
  have hD2:HasFDerivAt (fderiv ℝ (field m d))
      (secondOperator (x-p)-secondOperator (x-q)) x:=by
    apply hG.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (sub_ne_zero.mp hxp),eventually_ne_nhds (sub_ne_zero.mp hxq)] with z hzp hzq
    exact (hFirst z (sub_ne_zero.mpr hzp) (sub_ne_zero.mpr hzq)).fderiv
  have hC:ContDiffAt ℝ (⊤:ℕ∞) (field m d) x:=
    ((Vortex.kernel_contDiffAt hxp).comp x (contDiffAt_id.sub contDiffAt_const)).sub
      ((Vortex.kernel_contDiffAt hxq).comp x (contDiffAt_id.sub contDiffAt_const))
  have hDiff:(x-(m+d/2))-(x-(m-d/2))=-d:=by ring
  refine ⟨hC,hD,hD2,?_,?_,?_⟩
  · simpa only [field,hDiff,norm_neg] using norm_kernel_sub_le hr hp hm
  · rw [hD.fderiv]
    simpa only [p,q,hDiff,norm_neg] using TwoCenterMaterialGradientDifference.kernel_gradient_bound hr hp hm
  · rw [hD2.fderiv]
    simpa only [p,q,hDiff,norm_neg] using KernelSecondDifference.norm_secondOperator_sub_le hr hp hm

end EulerLean.Patch.NeutralPairPointField
