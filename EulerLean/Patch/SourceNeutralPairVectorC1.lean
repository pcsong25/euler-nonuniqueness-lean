import EulerLean.Patch.CanonicalFourTagPairDynamicsC1
import EulerLean.Patch.NeutralPairCentroidDynamics
import EulerLean.Patch.SourceCanonicalCompanionSharp

/-! Actual physical pair-vector jets with exact mutual average cancellation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNeutralPairVectorC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField CentroidAveragingError
open SourceCanonicalCompanionSharp
open scoped ENNReal Topology

private theorem companion_average (Γ:ℝ) (ρ:Fin 4→Plane→ℝ)
    (h1:∀i,MemLp (ρ i) 1 volume) (hTop:∀i,MemLp (ρ i) ⊤ volume)
    (P:Finset (Fin 4)) (i:Fin 4):
    let F:=fun x=>∑l∈Finset.univ\P,(Γ*strength l) • canonicalVelocity (ρ l) x
    Integrable (fun x=>ρ i x • F x) volume ∧
    (∫x,ρ i x • F x)=∑l∈Finset.univ\P,(Γ*strength l) • pairAverage (ρ i) (ρ l):=by
  have hRow (l:Fin 4):=pairAverage_fubini (h1 i) (hTop i) (h1 l)
  have he:(fun x=>ρ i x • ∑l∈Finset.univ\P,(Γ*strength l) • canonicalVelocity (ρ l) x)=
      fun x=>∑l∈Finset.univ\P,(Γ*strength l) • (ρ i x • canonicalVelocity (ρ l) x):=by
    funext x
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact smul_comm (ρ i x) (Γ*strength l) (canonicalVelocity (ρ l) x)
  dsimp only
  rw [he]
  refine ⟨integrable_finsetSum _ (fun l _=>(hRow l).2.1.smul (Γ*strength l)),?_⟩
  calc
    _=∑l∈Finset.univ\P,∫x,(Γ*strength l) • (ρ i x • canonicalVelocity (ρ l) x):=
      integral_finsetSum _ (fun l _=>(hRow l).2.1.smul (Γ*strength l))
    _= _:=by
      apply Finset.sum_congr rfl
      intro l _
      rw [integral_smul,(hRow l).2.2.2.1]

private theorem mutual_cancellation (Γ:ℝ) (ρ:Fin 4→Plane→ℝ)
    (h1:∀i,MemLp (ρ i) 1 volume) (hTop:∀i,MemLp (ρ i) ⊤ volume) (p:Fin 2):
    let F:=fun x=>∑l∈Finset.univ\pair p,(Γ*strength l) • canonicalVelocity (ρ l) x
    ClusterImpulse.averagedField (fun i=>Γ*strength i) ρ (tag p 0)-
      ClusterImpulse.averagedField (fun i=>Γ*strength i) ρ (tag p 1)=
      (∫x,ρ (tag p 0) x • F x)-(∫x,ρ (tag p 1) x • F x):=by
  have hs (i:Fin 4):pairAverage (ρ i) (ρ i)=0:=KernelMoment.integral_self_interactionDensity_eq_zero (h1 i) (hTop i)
  have h02:pairAverage (ρ 2) (ρ 0)= -pairAverage (ρ 0) (ρ 2):=
    (NeutralPairCentroidDynamics.pairAverage_swap (h1 0) (hTop 0) (h1 2) (hTop 2)).2.2
  have h13:pairAverage (ρ 3) (ρ 1)= -pairAverage (ρ 1) (ρ 3):=
    (NeutralPairCentroidDynamics.pairAverage_swap (h1 1) (hTop 1) (h1 3) (hTop 3)).2.2
  rw [(ClusterImpulse.averagedField_eq_pair_sum _ ρ h1 hTop (tag p 0)).2,
    (ClusterImpulse.averagedField_eq_pair_sum _ ρ h1 hTop (tag p 1)).2]
  dsimp only
  rw [(companion_average Γ ρ h1 hTop (pair p) (tag p 0)).2,
    (companion_average Γ ρ h1 hTop (pair p) (tag p 1)).2]
  have h0:(Finset.univ\({0,2}:Finset (Fin 4)))={1,3}:=by decide
  have h1':(Finset.univ\({1,3}:Finset (Fin 4)))={0,2}:=by decide
  fin_cases p <;> simp [pair,tag,h0,h1',Fin.sum_univ_four,strength,hs,h02,h13] <;> module

/-- Original canonical transport derives the ACTUAL vector jet. All singular
mutual and complementary averages are integrable before cancellation. -/
theorem at_time {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hCS:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i)) (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (p:Fin 2) {t:ℝ} (ht:t∈Ioo (0:ℝ) T):
    let F:=CanonicalPairCompanionMaterialC1.field Γ strength μ (pair p)
    let V:=ClusterVarianceDynamics.exteriorField (fun i=>Γ*strength i) μ (fun s=>canonicalVelocity (Ω s))
    let A:=fun i:Fin 2=>∫x,μ (tag p i) t x • F t x
    let W:=fun i:Fin 2=>∫x,μ (tag p i) t x • V t x
    (∀i:Fin 2,Integrable (fun x=>μ (tag p i) t x • F t x) volume ∧ Integrable (fun x=>μ (tag p i) t x • V t x) volume) ∧
    HasDerivAt (fun s=>centroid (μ (tag p 0)) s-centroid (μ (tag p 1)) s) (A 0-A 1+(W 0-W 1)) t:=by
  let ρ:=fun i=>μ i t
  let u:=fun s=>canonicalVelocity (Ω s)
  let V:=ClusterVarianceDynamics.exteriorField (fun i=>Γ*strength i) μ u
  have hc (i:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr i)
    (memLp_one_iff_integrable.mp (h1 i)) (hCS i) (hμ i)
  have hCur1 (i:Fin 4):MemLp (ρ i) 1 volume:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (h1 i) t (Ioo_subset_Icc_self ht)).1
  have hCurTop (i:Fin 4):MemLp (ρ i) ⊤ volume:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t (Ioo_subset_Icc_self ht)).1
  have hSelf (i:Fin 4):=(ClusterImpulse.averagedField_eq_pair_sum (fun i=>Γ*strength i) ρ hCur1 hCurTop i).1
  have hRemote (i:Fin 4):Integrable (fun x=>μ i t x • V t x) volume:=by
    simpa only [V,u,ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity,ρ,smul_sub] using!
      ((hc i).2.2.1 t (Ioo_subset_Icc_self ht)).sub (hSelf i)
  have hRate (i:Fin 4):centroidRate (μ i) u t=
      ClusterImpulse.averagedField (fun i=>Γ*strength i) ρ i+(∫x,μ i t x • V t x):=by
    change (∫x,μ i t x • u t x)=_
    have he:(fun x=>μ i t x • u t x)=(fun x=>μ i t x • canonicalVelocity (ClusterEnergy.vorticity (fun i=>Γ*strength i) ρ) x+μ i t x • V t x):=by
      funext x
      simp only [V,ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity,ρ,smul_sub]
      abel
    rw [he,integral_add (hSelf i) (hRemote i)]
    rfl
  have hD:=((hc (tag p 0)).2.2.2.1 t ht).sub ((hc (tag p 1)).2.2.2.1 t ht)
  change HasDerivAt _ (centroidRate (μ (tag p 0)) u t-centroidRate (μ (tag p 1)) u t) t at hD
  rw [hRate,hRate,←sub_add_sub_comm,mutual_cancellation Γ ρ hCur1 hCurTop p] at hD
  exact ⟨fun i=>⟨(companion_average Γ ρ hCur1 hCurTop (pair p) (tag p i)).1,hRemote _⟩,hD⟩

end EulerLean.Patch.SourceNeutralPairVectorC1
