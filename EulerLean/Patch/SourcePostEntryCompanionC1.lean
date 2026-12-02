import EulerLean.Patch.RestartedCanonicalTagData
import EulerLean.Patch.CanonicalPairCompanionMaterialC1

/-! Companion material regularity on the actual post-entry slab, original time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePostEntryCompanionC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

def domain (tin S r : ℝ) (μ : Fin 4→ℝ→Plane→ℝ) (P : Finset (Fin 4)) : Set (ℝ×Plane) :=
  {p|p.1∈Ioo tin (tin+S) ∧ ∃j∈P,p.2∈Metric.ball (centroid (μ j) p.1) r}

/-- Post-entry carrier/separation suffice. The true restarted maps and compact
representatives are derived, and every material identity is pulled BACK to the
original physical time and unchanged velocity. Zero duration is allowed. -/
theorem properties {T tin S r s ell : ℝ} (htin : 0≤tin) (hS : 0≤S) (hEnd : tin+S≤T)
    (hmargin : r+s<ell)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (Γ : ℝ) (ε : Fin 4→ℝ) (P : Finset (Fin 4))
    (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀i,MemLp (μ₀ i) 1 volume) (hTop : ∀i,MemLp (μ₀ i) ⊤ volume)
    (hμ : ∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier : ∀t∈Icc tin (tin+S),∀i:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ i) t) s→μ i t y=0)
    (hsep : ∀t∈Icc tin (tin+S),∀j∈P,∀l∈Finset.univ\P,
      ell≤‖centroid (μ j) t-centroid (μ l) t‖) :
    IsOpen (domain tin S r μ P) ∧
    ContDiffOn ℝ 1 (CanonicalPairCompanionMaterialC1.gradient Γ ε μ P) (domain tin S r μ P) ∧
    ∀p∈domain tin S r μ P,∀v:Plane,
      (∀l∈Finset.univ\P,Integrable (ExteriorMaterialRate.materialDensity
        (fun y=>(Γ*ε l)*μ l p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
      fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε μ P) p (1,v)=
        CanonicalPairCompanionMaterialC1.materialRate Γ ε μ Ω P p v := by
  by_cases hz : S=0
  · subst S
    have he : domain tin 0 r μ P=∅:=by ext p;simp [domain]
    rw [he]
    exact ⟨isOpen_empty,contDiffOn_empty,fun p hp=>by simp at hp⟩
  have hSpos : 0<S:=lt_of_le_of_ne hS (Ne.symm hz)
  let ν:=fun i:Fin 4=>fun u:ℝ=>μ i (tin+u)
  let ν₀:=fun i:Fin 4=>SourceInitialRearrangement.compactRepresentative
    (Metric.closedBall (centroid (μ i) tin) s) (μ i tin)
  let Ωs:=fun u:ℝ=>Ω (tin+u)
  let Xs:=Flow.RestartedIntervalFlow.forward tin X Y
  let Ys:=Flow.RestartedIntervalFlow.inverse tin X Y
  have hTime (u:ℝ) (hu:u∈Icc (0:ℝ) S) : tin+u∈Icc tin (tin+S):=by
    constructor <;> linarith only [hu.1,hu.2]
  have hData (i:Fin 4):=RestartedCanonicalTagData.properties htin hS hEnd hflow hΩtr hΩ1 hΩTop
    (htr i) (h1 i) (hTop i) (hμ i) (isCompact_closedBall _ _)
    (hcarrier tin ⟨le_rfl,by linarith only [hS]⟩ i)
  have hAll (i:Fin 4) : Flow.ExactTransportOn S (ν i) (ν₀ i) Xs ∧ MemLp (ν₀ i) 1 volume ∧
      HasCompactSupport (ν₀ i) ∧ AEStronglyMeasurable (Function.uncurry (ν i))
        (((volume:Measure ℝ).restrict (Icc 0 S)).prod (volume:Measure Plane)):=by
    rcases hData i with ⟨_,_,_,_,ht,_,h1,_,hc,hm⟩
    exact ⟨ht,h1,hc,hm⟩
  have hQual:=CanonicalPairCompanionMaterialC1.gradient_c1_material hSpos hmargin
    (hData 0).1 (hData 0).2.1 (hData 0).2.2.1 (hData 0).2.2.2.1 Γ ε P ν ν₀
    (fun i=>(hAll i).1) (fun i=>(hAll i).2.1) (fun i=>(hAll i).2.2.1) (fun i=>(hAll i).2.2.2)
    (fun u hu l _=>hcarrier _ (hTime u hu) l)
    (fun u hu j hj l hl=>hsep _ (hTime u hu) j hj l hl)
  let F:ℝ×Plane→ℝ×Plane:=fun p=>(p.1-tin,p.2)
  have hF : ContDiff ℝ (⊤:ℕ∞) F:=contDiff_fst.sub contDiff_const |>.prodMk contDiff_snd
  have hMap (p:ℝ×Plane) : p∈domain tin S r μ P ↔ F p∈CanonicalPairCompanionMaterialC1.domain S r ν P:=by
    constructor
    · rintro ⟨ht,j,hj,hx⟩
      apply mem_iUnion.mpr
      refine ⟨⟨j,hj⟩,?_,?_⟩
      · change p.1-tin∈Ioo (0:ℝ) S
        constructor <;> linarith only [ht.1,ht.2]
      · simpa only [F,ν,centroid,add_sub_cancel] using hx
    · intro hp
      obtain ⟨j,hj⟩:=mem_iUnion.mp hp
      refine ⟨?_,j,j.property,?_⟩
      · have hh : p.1-tin∈Ioo (0:ℝ) S:=hj.1
        constructor <;> linarith only [hh.1,hh.2]
      · simpa only [F,ν,centroid,add_sub_cancel] using hj.2
  have hU : domain tin S r μ P=F ⁻¹' CanonicalPairCompanionMaterialC1.domain S r ν P:=by
    ext p;exact hMap p
  have hEq : CanonicalPairCompanionMaterialC1.gradient Γ ε ν P ∘ F=
      CanonicalPairCompanionMaterialC1.gradient Γ ε μ P:=by
    funext p
    change fderiv ℝ (CanonicalPairCompanionMaterialC1.field Γ ε ν P (p.1-tin)) p.2=_
    congr 1
    funext x
    simp only [CanonicalPairCompanionMaterialC1.field,ν,add_sub_cancel]
  have hOpen : IsOpen (domain tin S r μ P):=by rw [hU];exact hQual.1.preimage hF.continuous
  refine ⟨hOpen,?_,?_⟩
  · rw [←hEq]
    exact hQual.2.1.comp (hF.of_le (by norm_num)).contDiffOn (fun p hp=>(hMap p).mp hp)
  · intro p hp v
    have hpF:=(hMap p).mp hp
    have hShift:=hQual.2.2 (F p) hpF v
    have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ (ℝ×Plane)) p:=by
      simpa only [F,Prod.sub_def,sub_zero,id_eq] using! (hasFDerivAt_id p).sub_const (tin,(0:Plane))
    have hD:=((hQual.2.1.contDiffAt (hQual.1.mem_nhds hpF)).differentiableAt (by norm_num)).hasFDerivAt.comp p hDF
    rw [hEq] at hD
    have hJet : fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε μ P) p (1,v)=
        fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε ν P) (F p) (1,v):=by
      rw [hD.fderiv,ContinuousLinearMap.comp_id]
    rw [hJet]
    simpa only [F,ν,Ωs,CanonicalPairCompanionMaterialC1.materialRate,add_sub_cancel] using hShift

end EulerLean.Patch.SourcePostEntryCompanionC1
