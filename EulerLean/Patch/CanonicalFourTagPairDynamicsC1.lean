import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.ClusterVarianceDynamics
import EulerLean.Vortex.GeneralPairs

/-!
# Actual four-tag centroid equations in the two neutral-pair coordinates

Source PDF15--17,42--44 and75. The SAME original canonical-total RLF
transports the four physical tags from ordinary initial L1/Top/compact
jointly measurable data. Actual canonical centroid transport gives closed
AC/interior C1 and every-interior derivatives before any point-pair
identity is used. Actual current L1/Top and singular weighted rows justify
the whole-cluster self velocity average. Total/self row integrability
precedes the hardcoded exterior row and the exact residual split.

The residual is LITERALLY the actual internal averaging error plus the
actual average of u_total minus the WHOLE signed cluster's canonical
field. The four literal strengths are Gamma*(+,+,-,-). GeneralPairs with
labels(0,2)/(1,3) gives the actual vector and midpoint jets, retaining each
original patch/remote residual and the physical circulation factor.
No centroid ODE, residual/velocity law, small chart, central symmetry,
phase, isolated orbit, outgoing growth or collision freedom is assumed.

All statements use the full original physical[0,T] and arbitrary real
Gamma, including zero. The algebraic point field uses the existing actual
zero-diagonal K convention; no regularity of that point field through a
collision is asserted. Pair growth, error estimates and stopped outgoing
geometry must be proved separately from these genuine equations.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalFourTagPairDynamicsC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open scoped ENNReal Topology

private theorem point_scaled (Γ:ℝ) (ρ:Fin 4→Plane→ℝ) (i:Fin 4) :
    CentroidAveragingError.pointField (fun j=>Γ*strength j) ρ i=
      Γ • field (fun j=>CorrectedEnergyStatic.center (ρ j)) i := by
  rw [field_eq_sum_erase]
  simp only [CentroidAveragingError.pointField,Finset.smul_sum,smul_smul]
  rfl

theorem source_data {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let w:=fun i:Fin 4=>Γ*strength i
    let u:=fun t=>canonicalVelocity (Ω t)
    let V:=ClusterVarianceDynamics.exteriorField w μ u
    let y:=fun t i=>centroid (μ i) t
    let E:=fun t i=>ClusterImpulse.internalError w (fun j=>μ j t) i+
      (∫x:Plane,μ i t x • V t x)
    (∀i,AbsolutelyContinuousOnInterval (fun t=>y t i) 0 T ∧
      ContDiffOn ℝ 1 (fun t=>y t i) (Ioo 0 T)) ∧
    (∀t∈Icc (0:ℝ) T,∀i,
      Integrable (fun x:Plane=>μ i t x • x) volume ∧
      Integrable (fun x:Plane=>μ i t x • canonicalVelocity (ClusterVarianceDynamics.clusterVorticity w μ t) x) volume ∧
      Integrable (fun x:Plane=>μ i t x • V t x) volume ∧
      centroidRate (μ i) u t=Γ • field (y t) i+E t i) ∧
    ∀t∈Ioo (0:ℝ) T,
      (∀i,HasDerivAt (fun s=>y s i) (Γ • field (y t) i+E t i) t) ∧
      HasDerivAt (fun s=>GeneralPairs.d₁ (y s))
        (Γ • GeneralPairs.vectorRate (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t))+
          (E t 0-E t 2)) t ∧
      HasDerivAt (fun s=>GeneralPairs.d₂ (y s))
        (Γ • GeneralPairs.vectorRate (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t))+
          (E t 1-E t 3)) t ∧
      HasDerivAt (fun s=>GeneralPairs.m₁ (y s))
        (Γ • (-kernel (GeneralPairs.d₁ (y t))+
          GeneralPairs.midpointCorrection (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t)))+
          (E t 0+E t 2)/2) t ∧
      HasDerivAt (fun s=>GeneralPairs.m₂ (y s))
        (Γ • (-kernel (GeneralPairs.d₂ (y t))+
          GeneralPairs.midpointCorrection (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t)))+
          (E t 1+E t 3)/2) t := by
  dsimp only
  let w:=fun i:Fin 4=>Γ*strength i
  let u:=fun t=>canonicalVelocity (Ω t)
  let V:=ClusterVarianceDynamics.exteriorField w μ u
  let y:=fun t i=>centroid (μ i) t
  let E:=fun t i=>ClusterImpulse.internalError w (fun j=>μ j t) i+
    (∫x:Plane,μ i t x • V t x)
  have hCent (i:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i)
  have hField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have hUnit : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hUnit] at hField
  obtain ⟨_,U,hU,_,_,_,_,_,hspeed,_⟩:=hField
  have hCur1 (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):MemLp (μ i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (h1 i) t ht).1
  have hCurTop (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):MemLp (μ i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t ht).1
  have hRows (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      Integrable (fun x:Plane=>μ i t x • canonicalVelocity (ClusterVarianceDynamics.clusterVorticity w μ t) x) volume ∧
      Integrable (fun x:Plane=>μ i t x • V t x) volume ∧
      centroidRate (μ i) u t=Γ • field (y t) i+E t i := by
    have hSelf:=(ClusterImpulse.averagedField_eq_pair_sum w (fun j=>μ j t) (hCur1 t ht) (hCurTop t ht) i).1
    have hTotal:=(hCent i).2.2.1 t ht
    have hExt : Integrable (fun x:Plane=>μ i t x • V t x) volume := by
      simpa only [V,u,ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity,smul_sub,Pi.sub_apply]
        using! hTotal.sub hSelf
    have hSplit : centroidRate (μ i) u t=ClusterImpulse.averagedField w (fun j=>μ j t) i+
        ∫x:Plane,μ i t x • V t x := by
      change (∫x:Plane,μ i t x • u t x)=_
      rw [show (fun x:Plane=>μ i t x • u t x)=
        (fun x:Plane=>μ i t x • canonicalVelocity (ClusterVarianceDynamics.clusterVorticity w μ t) x+
          μ i t x • V t x) by funext x;simp only [V,ClusterVarianceDynamics.exteriorField,smul_sub];abel]
      exact integral_add hSelf hExt
    refine ⟨hSelf,hExt,?_⟩
    dsimp only [E]
    rw [ClusterImpulse.internalError_eq_average_sub_point w (fun j=>μ j t) (hCur1 t ht) (hCurTop t ht),
      point_scaled,hSplit]
    change _=Γ • field (y t) i+(_-Γ • field (y t) i+_)
    abel
  have hD (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4):
      HasDerivAt (fun s=>y s i) (Γ • field (y t) i+E t i) t := by
    rw [←(hRows t (Ioo_subset_Icc_self ht) i).2.2]
    exact (hCent i).2.2.2.1 t ht
  refine ⟨fun i=>⟨(hCent i).2.1,(hCent i).2.2.2.2⟩,?_,?_⟩
  · intro t ht i
    refine ⟨?_,(hRows t ht i).1,(hRows t ht i).2.1,(hRows t ht i).2.2⟩
    obtain ⟨R,_hR,hCarrier⟩:=IntervalCentroidTransport.coarse_support hT hflow (htr i) (hc i) hU hspeed
    apply CenteredDensityEstimate.integrable_weighted (b:=(0:Plane)) (r:=R) (hCurTop t ht i) ?_ continuousOn_id
    filter_upwards [hCarrier t ht] with x hx
    intro hn
    exact hx (fun hin=>hn (Metric.ball_subset_closedBall hin))
  · intro t ht
    refine ⟨hD t ht,?_,?_,?_,?_⟩
    · have he : (Γ • field (y t) 0+E t 0)-(Γ • field (y t) 2+E t 2)=
          Γ • GeneralPairs.vectorRate (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t))+
            (E t 0-E t 2) := by
        rw [←GeneralPairs.d₁_field]
        simp only [GeneralPairs.d₁,smul_sub]
        module
      simpa only [GeneralPairs.d₁] using! ((hD t ht 0).sub (hD t ht 2)).congr_deriv he
    · have he : (Γ • field (y t) 1+E t 1)-(Γ • field (y t) 3+E t 3)=
          Γ • GeneralPairs.vectorRate (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t))+
            (E t 1-E t 3) := by
        rw [←GeneralPairs.d₂_field]
        simp only [GeneralPairs.d₂,smul_sub]
        module
      simpa only [GeneralPairs.d₂] using! ((hD t ht 1).sub (hD t ht 3)).congr_deriv he
    · have he : ((Γ • field (y t) 0+E t 0)+(Γ • field (y t) 2+E t 2))/2=
          Γ • (-kernel (GeneralPairs.d₁ (y t))+
            GeneralPairs.midpointCorrection (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t)))+
              (E t 0+E t 2)/2 := by
        rw [←GeneralPairs.m₁_field]
        simp only [GeneralPairs.m₁,Complex.real_smul]
        ring
      simpa only [GeneralPairs.m₁,Pi.add_apply] using!
        (((hD t ht 0).add (hD t ht 2)).div_const (2:Plane)).congr_deriv he
    · have he : ((Γ • field (y t) 1+E t 1)+(Γ • field (y t) 3+E t 3))/2=
          Γ • (-kernel (GeneralPairs.d₂ (y t))+
            GeneralPairs.midpointCorrection (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t)))+
              (E t 1+E t 3)/2 := by
        rw [←GeneralPairs.m₂_field]
        simp only [GeneralPairs.m₂,Complex.real_smul]
        ring
      simpa only [GeneralPairs.m₂,Pi.add_apply] using!
        (((hD t ht 1).add (hD t ht 3)).div_const (2:Plane)).congr_deriv he

end EulerLean.Patch.CanonicalFourTagPairDynamicsC1
