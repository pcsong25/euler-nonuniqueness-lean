import EulerLean.Patch.LogEnergyCancellation
import EulerLean.Patch.ClusterCorrectedTransport
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Original external work through distinct actual local spatial streams

At one selected ORIGINAL time, the total density is the literal signed
finite sum. Genuine current L1/top and one actual coarse carrier derive
its actual canonical potential/gradient and finite speed. Bounded original
u gives the actual exterior's measurability and bound. Every row-weighted
potential/exterior test and each local stream cross test is genuinely L1
BEFORE finite signed expansion and the source7.3 cancellation.

Each local scalar may be different and is required to be differentiable
with the actual exterior perpendicular gradient only on its own active
row, AE. No global scalar, joint Pe, assigned velocity splitting, incoming
cross integrability, material jet or PDE/energy time law is assumed.
Kernel K remains x-perp/|x|^2, with no 1/(2*pi) rescaling.
-/

noncomputable section
namespace EulerLean.Patch.LocalStreamExternalRateCancellation
open Set Filter MeasureTheory Euler LogPotentialGradient
open ClusterCorrectedTransport LogEnergyCancellation
open scoped ENNReal Topology

/-- A genuine original potential row is L1 against ANY L1 weight and
bounded measurable velocity; no continuity of that velocity is needed. -/
theorem potential_row_integrable {w a : Plane→ℝ}
    (hw1 : MemLp w 1 volume) (hwTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (0:Plane) R→w x=0)
    (ha : Integrable a volume) {v : Plane→Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀x:Plane,‖v x‖≤U) :
    Integrable (fun x:Plane=>a x*fderiv ℝ (potential w) x (v x)) volume := by
  let C:=2*Real.pi*(eLpNorm w ⊤ volume).toReal+(eLpNorm w 1 volume).toReal
  have hC : 0≤C := by dsimp only [C];positivity
  have hU : 0≤U := (norm_nonneg (v 0)).trans (hspeed 0)
  have hcan:=aestronglyMeasurable_canonicalVelocity hw1.aestronglyMeasurable
  have hJ : Continuous (fun z:Plane=>-perp z) := by unfold perp;fun_prop
  have hgrad : AEStronglyMeasurable (fun x:Plane=>-perp (canonicalVelocity w x)) volume :=
    hJ.comp_aestronglyMeasurable hcan
  have hi : Integrable (fun x:Plane=>a x*inner ℝ (-perp (canonicalVelocity w x)) (v x)) volume := by
    apply (ha.norm.mul_const (C*U)).mono' (ha.aestronglyMeasurable.mul (hgrad.inner hv))
    filter_upwards [] with x
    change ‖a x * inner ℝ (-perp (canonicalVelocity w x)) (v x)‖ ≤ ‖a x‖ * (C*U)
    rw [norm_mul]
    have hnorm : ‖-perp (canonicalVelocity w x)‖≤C := by
      simpa only [norm_neg,perp,norm_mul,Complex.norm_I,one_mul] using norm_canonicalVelocity_le_one_top hw1 hwTop x
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul hnorm (hspeed x) (norm_nonneg _) hC)) (norm_nonneg _)
  apply hi.congr
  filter_upwards [] with x
  rw [← gradient_potential hw1 hwTop hs x,inner_gradient_left]

/-- All actual row integrabilities precede the finite signed identity.
Each Phi_i is required only on its OWN actual active row. -/
theorem externalRate_eq_sum {ι:Type*} [Fintype ι]
    (ε:ι→ℝ) (μ:ι→ℝ→Plane→ℝ) (u:ℝ→Plane→Plane) (t:ℝ)
    (h1:∀i,MemLp (μ i t) 1 volume) (hTop:∀i,MemLp (μ i t) ⊤ volume)
    {R:ℝ} (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (0:Plane) R→μ i t x=0)
    (hu:AEStronglyMeasurable (u t) volume) {U:ℝ} (hspeed:∀x:Plane,‖u t x‖≤U)
    (Φ:ι→Plane→ℝ)
    (hDiff:∀i,∀ᵐx∂(volume:Measure Plane),μ i t x≠0→DifferentiableAt ℝ (Φ i) x)
    (hmatch:∀i,∀ᵐx∂(volume:Measure Plane),μ i t x≠0→
      perp (gradient (Φ i) x)=u t x-canonicalVelocity (total ε μ t) x) :
    let w:=total ε μ t
    let V:=fun x:Plane=>u t x-canonicalVelocity w x
    (∀i,Integrable (fun x:Plane=>μ i t x*fderiv ℝ (potential w) x (V x)) volume ∧
      Integrable (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (canonicalVelocity w x)) volume ∧
      Integrable (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (u t x)) volume ∧
      Integrable (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (V x)) volume) ∧
      Integrable (fun x:Plane=>w x*fderiv ℝ (potential w) x (V x)) volume ∧
      externalRate (total ε μ) u t=∑i,ε i*(∫x:Plane,μ i t x*fderiv ℝ (Φ i) x (u t x)) := by
  let w:=total ε μ t
  let V:=fun x:Plane=>u t x-canonicalVelocity w x
  have hw1 : MemLp w 1 volume:=ClusterEnergy.memLp_vorticity ε (fun i=>μ i t) h1
  have hwTop : MemLp w ⊤ volume:=ClusterEnergy.memLp_vorticity ε (fun i=>μ i t) hTop
  have hsw : ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (0:Plane) R→w x=0 :=
    ClusterEnergy.support_vorticity ε (fun i=>μ i t) hs
  let C:=2*Real.pi*(eLpNorm w ⊤ volume).toReal+(eLpNorm w 1 volume).toReal
  have hVASM : AEStronglyMeasurable V volume:=hu.sub
    (aestronglyMeasurable_canonicalVelocity hw1.aestronglyMeasurable)
  have hVB (x:Plane) : ‖V x‖≤U+C :=
    (norm_sub_le _ _).trans (add_le_add (hspeed x) (norm_canonicalVelocity_le_one_top hw1 hwTop x))
  have hpot (i:ι) : Integrable (fun x:Plane=>μ i t x*fderiv ℝ (potential w) x (V x)) volume :=
    potential_row_integrable hw1 hwTop hsw (memLp_one_iff_integrable.mp (h1 i)) hVASM hVB
  have hCross (i:ι) :
      (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (canonicalVelocity w x))=ᵐ[volume]
        (fun x:Plane=>-(μ i t x*fderiv ℝ (potential w) x (V x))) ∧
      (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (u t x))=ᵐ[volume]
        (fun x:Plane=>-(μ i t x*fderiv ℝ (potential w) x (V x))) ∧
      (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (V x))=ᵐ[volume]0 := by
    have hBoth : ∀ᵐx∂(volume:Measure Plane),
        μ i t x*fderiv ℝ (Φ i) x (canonicalVelocity w x)=-(μ i t x*fderiv ℝ (potential w) x (V x)) ∧
        μ i t x*fderiv ℝ (Φ i) x (u t x)=-(μ i t x*fderiv ℝ (potential w) x (V x)) ∧
        μ i t x*fderiv ℝ (Φ i) x (V x)=0 := by
      filter_upwards [hDiff i,hmatch i] with x hd hm
      by_cases hz:μ i t x=0
      · simp only [hz,zero_mul,neg_zero,and_self]
      have hc:=stream_cross_identity hw1 hwTop hsw (hd hz).hasFDerivAt (hm hz)
      have hzero : fderiv ℝ (Φ i) x (u t x)-fderiv ℝ (Φ i) x (canonicalVelocity w x)=0 := by
        simpa only [map_sub] using hc.2
      exact ⟨by rw [hc.1];ring,by rw [sub_eq_zero.mp hzero,hc.1];ring,by rw [hc.2,mul_zero]⟩
    exact ⟨hBoth.mono fun _ h=>h.1,hBoth.mono fun _ h=>h.2.1,hBoth.mono fun _ h=>h.2.2⟩
  have hRows (i:ι) :
      Integrable (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (canonicalVelocity w x)) volume ∧
      Integrable (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (u t x)) volume ∧
      Integrable (fun x:Plane=>μ i t x*fderiv ℝ (Φ i) x (V x)) volume :=
    ⟨(hpot i).neg.congr (hCross i).1.symm,(hpot i).neg.congr (hCross i).2.1.symm,
      (integrable_zero Plane ℝ volume).congr (hCross i).2.2.symm⟩
  have hWhole:=((split_integrability hw1 hwTop hsw hu hspeed).2.2)
  have hIntegral (i:ι) : (∫x:Plane,μ i t x*fderiv ℝ (Φ i) x (u t x))=
      -(∫x:Plane,μ i t x*fderiv ℝ (potential w) x (V x)) :=
    (integral_congr_ae (hCross i).2.1).trans (integral_neg _)
  have hSum : (∫x:Plane,w x*fderiv ℝ (potential w) x (V x))=
      ∑i,ε i*(∫x:Plane,μ i t x*fderiv ℝ (potential w) x (V x)) := by
    have heq (x:Plane) : w x*fderiv ℝ (potential w) x (V x)=
        ∑i,ε i*(μ i t x*fderiv ℝ (potential w) x (V x)) := by
      dsimp only [w,total,ClusterEnergy.vorticity]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [show (fun x:Plane=>w x*fderiv ℝ (potential w) x (V x))=_ from funext heq,
      integral_finsetSum Finset.univ (fun i _=>(hpot i).const_mul (ε i))]
    exact Finset.sum_congr rfl fun i _=>integral_const_mul _ _
  refine ⟨fun i=>⟨hpot i,(hRows i).1,(hRows i).2.1,(hRows i).2.2⟩,hWhole,?_⟩
  change -(∫x:Plane,w x*fderiv ℝ (potential w) x (V x))=_
  rw [hSum]
  simp_rw [hIntegral,mul_neg,Finset.sum_neg_distrib]

end EulerLean.Patch.LocalStreamExternalRateCancellation
