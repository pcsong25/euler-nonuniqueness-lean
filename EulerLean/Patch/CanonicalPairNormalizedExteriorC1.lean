import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.CanonicalPairExteriorMaterialC1
import EulerLean.Patch.NeutralPairCentroidDynamics

/-!
# Actual normalized neutral-pair exterior

PDF23--25, (3.11). A fixed Fin2 equivalence preserves the physical
P-sum, including its original signs. INITIAL one/Top and SAME original
transport derive the genuine physical and normalized singular rows
BEFORE identifying the actual total-minus-pair exterior. Probability
components have divisor ONE, with unshifted x=d*y and original time.
Normalized RLF/total transport, regularity and inherited concentration
already have separate actual producers; none is assumed here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairNormalizedExteriorC1
open Set MeasureTheory Euler SourceNormalizationJetsC1
open scoped ENNReal

theorem pair_vorticity_reindex {ι:Type*} (P:Finset ι) (e:Fin 2≃P)
    (w:ι→ℝ) (μ:ι→Plane→ℝ) :
    ClusterEnergy.vorticity (fun i:Fin 2=>w (e i)) (fun i=>μ (e i))=
      fun x=>∑l∈P,w l*μ l x:=by
  funext x
  change (∑i:Fin 2,w (e i)*μ (e i) x)=_
  exact (e.sum_comp (fun j:P=>w j*μ j x)).trans (Finset.sum_coe_sort P (fun l=>w l*μ l x))

theorem transported_exterior {T d Γ τ:ℝ} (hd:0<d) (hΓ:0<Γ) (hτ:τ=d^2/Γ)
    (tin:ℝ) (ε:Fin 4→ℝ) (P:Finset (Fin 4)) (e:Fin 2≃P)
    (hSigns:∀i,ε (e i)=NeutralPairCentroidDynamics.strengths i)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀l∈P,Flow.ExactTransportOn T (μ l) (μ₀ l) X)
    (h1:∀l∈P,MemLp (μ₀ l) 1 volume) (hTop:∀l∈P,MemLp (μ₀ l) ⊤ volume)
    (s:ℝ) (ht:time tin τ s∈Icc (0:ℝ) T) (y:Plane) :
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ (e i))
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε μ Ω P
    Integrable (fun x:Plane=>(∑l∈P,(Γ*ε l)*μ l (time tin τ s) x) • kernel (d • y-x)) volume ∧
      Integrable (fun z:Plane=>ClusterVarianceDynamics.clusterVorticity
        NeutralPairCentroidDynamics.strengths ν s z • kernel (y-z)) volume ∧
      ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un s y=
        velocity tin τ d F s y:=by
  dsimp only
  have hPair (a:ℝ):ClusterVarianceDynamics.clusterVorticity
      (fun i:Fin 2=>Γ*NeutralPairCentroidDynamics.strengths i) (fun i=>μ (e i)) a=
      fun x=>∑l∈P,(Γ*ε l)*μ l a x:=by
    have hWeight:(fun i:Fin 2=>Γ*NeutralPairCentroidDynamics.strengths i)=
        fun i:Fin 2=>Γ*ε (e i):=by
      funext i
      rw [hSigns i]
    change ClusterEnergy.vorticity (fun i:Fin 2=>Γ*NeutralPairCentroidDynamics.strengths i)
      (fun i=>μ (e i) a)=_
    rw [hWeight]
    exact pair_vorticity_reindex P e (fun l=>Γ*ε l) (fun l=>μ l a)
  have hPhysical:ClusterVarianceDynamics.exteriorField
      (fun i:Fin 2=>Γ*NeutralPairCentroidDynamics.strengths i) (fun i=>μ (e i))
      (fun t=>canonicalVelocity (Ω t))=CanonicalPairExteriorMaterialC1.field Γ ε μ Ω P:=by
    funext a x
    dsimp only [ClusterVarianceDynamics.exteriorField]
    rw [hPair]
    rfl
  have hh:=SourceNormalizationExteriorC1.transported_exteriorField hd hΓ hτ tin
    NeutralPairCentroidDynamics.strengths hflow (fun i=>htr (e i) (e i).property)
      (fun i=>h1 (e i) (e i).property) (fun i=>hTop (e i) (e i).property) s ht y
  exact ⟨by simpa only [hPair] using hh.1,hh.2.1,by simpa only [hPhysical] using hh.2.2⟩

end EulerLean.Patch.CanonicalPairNormalizedExteriorC1
