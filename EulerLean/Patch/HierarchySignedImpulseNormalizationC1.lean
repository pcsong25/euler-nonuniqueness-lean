import EulerLean.Patch.HierarchySignedImpulseDynamicsC1
import EulerLean.Patch.SpatialDensityMoments
import EulerLean.Vortex.CenteredChart

/-!
# Actual signed impulse and the normalized density midpoint offset

Source printed23,43--44. Original total/tag transport gives genuine physical
weighted first rows before the two-dimensional density substitution proves
normalized first integrability and actual centroid scaling. The signed
physical impulse is exactly twice circulation times physical length times
the offset of the ACTUAL normalized density centers. The unsigned mean is
not a signed impulse, and current impulse is not assumed zero.

This closed-query identity adds no chart, phase, carrier, time jet, initial
zero, growth law, field certificate or clock reset. All source scales and
labels are the original ones. No normalization by circulation is applied
to the component probability density.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySignedImpulseNormalizationC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex
open ConfigurationField CanonicalSpatialRescaling
open scoped ENNReal Topology

theorem at_time {T q L:ℝ} (hT:0<T) {m N:ℕ} (hmN:m≤N)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hCS:∀i,HasCompactSupport (μ₀ m i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ m i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (t:ℝ) (ht:t∈Icc (0:ℝ) T):
    let Γ:=Scales.Gamma q L m
    let d:=Scales.d q L m
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ m)
    let ν:=fun i=>density d 1 (μ m i t)
    let I:=TransportMoment.centroid ω t
    let ξ:=(CenteredChart.axesCLM (fun i=>center (ν i))).2
    (∀i,Integrable (fun x:Plane=>μ m i t x • x) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧
      center (ν i)=d⁻¹ • center (μ m i t)) ∧
    Integrable (fun x:Plane=>ω t x • x) volume ∧
    I=(∑i:Fin 4,(Γ*strength i) • center (μ m i t)) ∧
    I=(2*Γ*d) • ξ ∧ ξ=(2*Γ*d)⁻¹ • I ∧ ‖ξ‖=‖I‖/(2*Γ*d) :=by
  dsimp only
  let Γ:=Scales.Gamma q L m
  let d:=Scales.d q L m
  let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Γ*strength i) (μ m)
  let ν:=fun i=>density d 1 (μ m i t)
  let I:=TransportMoment.centroid ω t
  let b:=fun i=>center (μ m i t)
  let bn:=fun i=>center (ν i)
  let ξ:=(CenteredChart.axesCLM bn).2
  have hΓ:0<Γ:=Scales.Gamma_pos q L m
  have hd:0<d:=Scales.d_pos q L m
  obtain ⟨_,_,_,_,_,hCurrent,_,_⟩:=HierarchySignedImpulseDynamicsC1.at_index hT hmN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hCS hμ
  have hNow:=hCurrent t ht
  have hMom (i:Fin 4):Integrable (fun x:Plane=>μ m i t x • x) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧ center (ν i)=d⁻¹ • b i:=
    ⟨(hNow.1 i).1,SpatialDensityMoments.first_moment hd (hNow.1 i).1⟩
  have hBn:bn=d⁻¹ • b:=by
    funext i
    exact (hMom i).2.2
  have hAxes:CenteredChart.axesCLM bn=d⁻¹ • CenteredChart.axesCLM b:=by
    rw [hBn,map_smul]
  have hξ:ξ=d⁻¹ • midpointOffset (b 0) (b 1) (b 2) (b 3):=
    congrArg Prod.snd hAxes
  have hPhysical:d • ξ=midpointOffset (b 0) (b 1) (b 2) (b 3):=by
    rw [hξ,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hSum:I=(∑i:Fin 4,(Γ*strength i) • b i):=hNow.2.2.2.2.2.1
  have hImpulse:I=(2*Γ*d) • ξ:=by
    calc
      I=∑i:Fin 4,(Γ*strength i) • b i:=hSum
      _=Γ • b 0+Γ • b 1-Γ • b 2-Γ • b 3:=by
        simp [Fin.sum_univ_four,strength,sub_eq_add_neg]
      _=(2*Γ) • midpointOffset (b 0) (b 1) (b 2) (b 3):=
        signed_impulse_eq Γ (b 0) (b 1) (b 2) (b 3)
      _=(2*Γ*d) • ξ:=by rw [←hPhysical,smul_smul]
  have hc:0<2*Γ*d:=mul_pos (mul_pos (by norm_num) hΓ) hd
  have hInverse:ξ=(2*Γ*d)⁻¹ • I:=by
    rw [hImpulse,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  refine ⟨hMom,hNow.2.1,hSum,hImpulse,hInverse,?_⟩
  change ‖ξ‖=‖I‖/(2*Γ*d)
  rw [hInverse,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),div_eq_mul_inv,mul_comm]

end EulerLean.Patch.HierarchySignedImpulseNormalizationC1
