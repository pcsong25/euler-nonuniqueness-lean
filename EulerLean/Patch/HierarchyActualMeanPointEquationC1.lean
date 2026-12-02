import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.HierarchyCentroidAverage
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual mean point equation at every finite index

Source printed49--51. Original canonical transport gives the true
interior centroid jets; singular self integrability precedes self
cancellation. The unsigned mean retains the WHOLE nonself observer
correction and THREE signed companion covariances. No graph, chart,
geometry, variance bound or assigned temporal law is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyActualMeanPointEquationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex CorrectedEnergyStatic
open scoped ENNReal Topology

theorem at_time {T q L:ℝ} (hT:0<T) {N:ℕ} (ε:Fin 4→ℝ)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀m≤N,∀i,Flow.ExactTransportOn T (μ m i) (μ₀ m i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀m≤N,∀i,MemLp (μ₀ m i) 1 volume)
    (hTop:∀m≤N,∀i,MemLp (μ₀ m i) ⊤ volume)
    (hCS:∀m≤N,∀i,HasCompactSupport (μ₀ m i))
    (hμ:∀m≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ m i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
    let b:=fun m i=>center (μ m i t)
    let W:=fun m i=>HierarchyVelocitySplitting.nonself q L N m i ε (fun j l=>μ j l t)
    let F:=fun m=>HierarchyExteriorFiniteGradient.field q L N m ε (fun j l=>μ j l t)
    let point:=fun m i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L m*ε l) • kernel (b m i-b m l)
    let r:=fun m i=>(∫x:Plane,μ m i t x • W m i x)-(F m (b m i)+point m i)
    let Rmean:=fun m=>SourceRigidResidual.mean (r m)
    let c:=fun m s=>SourceRigidResidual.mean (fun i=>centroid (μ m i) s)
    (∀m≤N,∀i,Integrable (fun x:Plane=>μ m i t x • canonicalVelocity (Ω t) x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • W m i x) volume ∧
      (∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x)=∫x:Plane,μ m i t x • W m i x) ∧
    ∀m≤N,
      HasDerivAt (c m) (SourceRigidResidual.mean (fun i=>F m (b m i))+
        SourceRigidResidual.mean (point m)+Rmean m) t ∧
      deriv (c m) t-SourceRigidResidual.mean (fun i=>F m (b m i))=
        SourceRigidResidual.mean (point m)+Rmean m :=by
  dsimp only
  classical
  let b:=fun m i=>center (μ m i t)
  let W:=fun m i=>HierarchyVelocitySplitting.nonself q L N m i ε (fun j l=>μ j l t)
  let F:=fun m=>HierarchyExteriorFiniteGradient.field q L N m ε (fun j l=>μ j l t)
  let point:=fun m i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L m*ε l) • kernel (b m i-b m l)
  let r:=fun m i=>(∫x:Plane,μ m i t x • W m i x)-(F m (b m i)+point m i)
  let Rmean:=fun m=>SourceRigidResidual.mean (r m)
  let c:=fun m s=>SourceRigidResidual.mean (fun i=>centroid (μ m i) s)
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hNow1 (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (h1 m hm i) t htC).1
  have hNowTop (m:ℕ) (hm:m≤N) (i:Fin 4):MemLp (μ m i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr m hm i) (hTop m hm i) t htC).1
  have hVel (x:Plane):canonicalVelocity (Ω t) x=
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun j l=>μ j l t)) x:=
    (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit
      h1 hTop t htC x).2.2.2.1
  have hRows (m:ℕ) (hm:m≤N) (i:Fin 4):
      Integrable (fun x:Plane=>μ m i t x • canonicalVelocity (Ω t) x) volume ∧
      Integrable (fun x:Plane=>μ m i t x • W m i x) volume ∧
      (∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x)=∫x:Plane,μ m i t x • W m i x:=by
    have hs:=HierarchyCentroidAverage.self_free_mean q L hm ε (fun j l=>μ j l t) i hNow1 hNowTop
    have he:(fun x:Plane=>μ m i t x • canonicalVelocity (Ω t) x)=
        fun x:Plane=>μ m i t x • canonicalVelocity
          (HierarchyVelocitySplitting.density q L N ε (fun j l=>μ j l t)) x:=by
      funext x
      rw [hVel]
    rw [he]
    exact ⟨hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩
  refine ⟨hRows,?_⟩
  intro m hm
  have hJet (i:Fin 4):HasDerivAt (centroid (μ m i))
      (F m (b m i)+point m i+r m i) t:=by
    have hj:=(CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr m hm i)
      (memLp_one_iff_integrable.mp (h1 m hm i)) (hCS m hm i) (hμ m hm i)).2.2.2.1 t ht
    have he:(∫x:Plane,μ m i t x • canonicalVelocity (Ω t) x)=F m (b m i)+point m i+r m i:=by
      rw [(hRows m hm i).2.2]
      dsimp only [r]
      simp only [←add_sub_assoc,add_sub_cancel_left]
    rw [he] at hj
    exact hj
  have hMeanJet:HasDerivAt (c m) (SourceRigidResidual.mean
      (fun i=>F m (b m i)+point m i+r m i)) t:=by
    have he (v:Plane):v/4=(1/4:ℝ) • v:=by
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    simp_rw [he]
    exact HasDerivAt.const_smul (1/4:ℝ) ((((hJet 0).add (hJet 1)).add (hJet 2)).add (hJet 3))
  have hMeanSum (v:Fin 4→Plane):SourceRigidResidual.mean v=(∑i:Fin 4,v i)/4:=by
    rw [Fin.sum_univ_four]
    rfl
  have hMeanRate:SourceRigidResidual.mean (fun i=>F m (b m i)+point m i+r m i)=
      SourceRigidResidual.mean (fun i=>F m (b m i))+SourceRigidResidual.mean (point m)+Rmean m:=by
    dsimp only [Rmean]
    rw [hMeanSum,hMeanSum,hMeanSum,hMeanSum,Finset.sum_add_distrib,Finset.sum_add_distrib,
      add_div,add_div]
  rw [hMeanRate] at hMeanJet
  refine ⟨hMeanJet,?_⟩
  rw [hMeanJet.deriv,add_assoc,add_sub_cancel_left]

end EulerLean.Patch.HierarchyActualMeanPointEquationC1
