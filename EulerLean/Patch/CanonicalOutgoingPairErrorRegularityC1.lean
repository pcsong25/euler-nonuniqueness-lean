import EulerLean.Patch.CanonicalNormalizedPairDynamicsC1
import EulerLean.Vortex.SourceArcTrajectoryComparison
import EulerLean.Foundation.LogDistanceAC

/-!
# Actual outgoing pair-error regularity on the original clock

Source PDF41--42. Original canonical transport supplies the normalized
centroid and translated pair jets, with both first moments established
before scaling. The SAME fixed rotated isolated orbit supplies genuine
reference jets and closed AC. Four actual complex differences then give
the two SUM-of-norm errors. Their real AC and AE derivative inequalities
include zeros; no chosen maximizer, patch ODE or quantitative error law is
assumed. No phase, physical frame, original age or source clock is reset.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalOutgoingPairErrorRegularityC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem midpoint_ac {f g:ℝ→Plane} {S:ℝ}
    (hf:AbsolutelyContinuousOnInterval f 0 S) (hg:AbsolutelyContinuousOnInterval g 0 S) :
    AbsolutelyContinuousOnInterval (fun s=>(f s+g s)/2) 0 S := by
  have hh:=(hf.add hg).const_smul (1/2:ℝ)
  have he:(fun s=>(1/2:ℝ) • (f s+g s))=(fun s=>(f s+g s)/2):=by
    funext s
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact one_div_mul_eq_div _ _
  change AbsolutelyContinuousOnInterval (fun s=>(1/2:ℝ) • (f s+g s)) 0 S at hh
  rw [he] at hh
  exact hh

private theorem norm_sum {f g:ℝ→Plane} {S:ℝ} (hS:0≤S)
    (hf:AbsolutelyContinuousOnInterval f 0 S) (hg:AbsolutelyContinuousOnInterval g 0 S)
    (hD:∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s ∧ HasDerivAt g (deriv g s) s) :
    AbsolutelyContinuousOnInterval (fun s=>‖f s‖+‖g s‖) 0 S ∧
      (∀s:ℝ,0≤‖f s‖+‖g s‖) ∧
      ∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),
        deriv (fun t=>‖f t‖+‖g t‖) s≤‖deriv f s‖+‖deriv g s‖ := by
  have hnf:=LogDistanceAC.absolutelyContinuous_norm hf
  have hng:=LogDistanceAC.absolutelyContinuous_norm hg
  refine ⟨hnf.add hng,fun _=>add_nonneg (norm_nonneg _) (norm_nonneg _),?_⟩
  filter_upwards [hnf.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
    hng.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with s hfs hgs hs
  have hs':s∈uIcc (0:ℝ) S:=by simpa only [uIcc_of_le hS] using Ioo_subset_Icc_self hs
  have hfn:HasDerivAt (fun t=>‖f t‖) (deriv (fun t=>‖f t‖) s) s:=(hfs hs').hasDerivAt
  have hgn:HasDerivAt (fun t=>‖g t‖) (deriv (fun t=>‖g t‖) s) s:=(hgs hs').hasDerivAt
  have hSum:= (hfn.add hgn).deriv
  change deriv (fun t=>‖f t‖+‖g t‖) s=_ at hSum
  rw [hSum]
  exact add_le_add (LogDistanceAC.norm_derivative_le (hD s hs).1 hfn)
    (LogDistanceAC.norm_derivative_le (hD s hs).2 hgn)

theorem source_data {T d Γ τ S tin:ℝ} (hT:0<T) (hd:0<d) (hΓ:0<Γ)
    (hτ:τ=d^2/Γ) (hS:0≤S) (htin:0≤tin) (hEnd:tin+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    {a:ℝ} (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree:∀t∈Ioi a,u t∈Vortex.collisionFree) (qrot:Circle) :
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let cn:=fun s=>d⁻¹ • c (time tin τ s)
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-cn s-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-cn s-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    (∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      deriv Ev s≤‖deriv δd₁ s‖+‖deriv δd₂ s‖) ∧
    ∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      deriv Em s≤‖deriv δm₁ s‖+‖deriv δm₂ s‖ := by
  dsimp only
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let cn:=fun s=>d⁻¹ • c (time tin τ s)
  let z:=SourceArcCenteredReference.reference qrot u
  let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let δm₁:=fun s=>GeneralPairs.m₁ (y s)-cn s-GeneralPairs.m₁ (z s)
  let δm₂:=fun s=>GeneralPairs.m₂ (y s)-cn s-GeneralPairs.m₂ (z s)
  have hData:=CanonicalNormalizedPairDynamicsC1.source_data hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ
  rcases hData with ⟨hMom,_,_,hPair,hPairD⟩
  have hzAC:=SourceArcTrajectoryComparison.reference_ac ha hS u hu hfree qrot
  have hzD (s:ℝ) (hs:s∈Ioo (0:ℝ) S):HasDerivAt z (field (z s)) s:=
    RotationNormalization.hasDerivAt_rotateConfiguration qrot
      (proposition22_central_pairs (hu s (ha.trans hs.1)) (hfree s (ha.trans hs.1))).2.1
  have hzRow (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i:Fin 4):
      HasDerivAt (fun t=>z t i) (field (z s) i) s:=
    (show (Configuration→L[ℝ]Plane) from ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt s (hzD s hs)
  have hd₁AC:AbsolutelyContinuousOnInterval δd₁ 0 S:=
    (hPair _ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl)).1.sub ((hzAC 0).sub (hzAC 2))
  have hd₂AC:AbsolutelyContinuousOnInterval δd₂ 0 S:=
    (hPair _ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl))).1.sub ((hzAC 1).sub (hzAC 3))
  have hm₁AC:AbsolutelyContinuousOnInterval δm₁ 0 S:=
    (hPair _ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl)))).1.sub (midpoint_ac (hzAC 0) (hzAC 2))
  have hm₂AC:AbsolutelyContinuousOnInterval δm₂ 0 S:=
    (hPair _ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl)))).1.sub (midpoint_ac (hzAC 1) (hzAC 3))
  have hD (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      HasDerivAt δd₁ (deriv δd₁ s) s ∧ HasDerivAt δd₂ (deriv δd₂ s) s ∧
      HasDerivAt δm₁ (deriv δm₁ s) s ∧ HasDerivAt δm₂ (deriv δm₂ s) s:=by
    have hActual:=hPairD s hs
    have h1D:=(hActual.1.sub ((hzRow s hs 0).sub (hzRow s hs 2))).differentiableAt.hasDerivAt
    have h2D:=(hActual.2.1.sub ((hzRow s hs 1).sub (hzRow s hs 3))).differentiableAt.hasDerivAt
    have h3D:=(hActual.2.2.1.sub (((hzRow s hs 0).add (hzRow s hs 2)).div_const (2:Plane))).differentiableAt.hasDerivAt
    have h4D:=(hActual.2.2.2.sub (((hzRow s hs 1).add (hzRow s hs 3)).div_const (2:Plane))).differentiableAt.hasDerivAt
    exact ⟨h1D,h2D,h3D,h4D⟩
  have hv:=norm_sum hS hd₁AC hd₂AC (fun s hs=>⟨(hD s hs).1,(hD s hs).2.1⟩)
  have hm:=norm_sum hS hm₁AC hm₂AC (fun s hs=>⟨(hD s hs).2.2.1,(hD s hs).2.2.2⟩)
  refine ⟨hMom,?_,hv.1,hm.1,fun s=>⟨hv.2.1 s,hm.2.1 s⟩,hv.2.2,hm.2.2⟩
  intro f hf
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨hd₁AC,fun s hs=>(hD s hs).1⟩
  · exact ⟨hd₂AC,fun s hs=>(hD s hs).2.1⟩
  · exact ⟨hm₁AC,fun s hs=>(hD s hs).2.2.1⟩
  · exact ⟨hm₂AC,fun s hs=>(hD s hs).2.2.2⟩

end EulerLean.Patch.CanonicalOutgoingPairErrorRegularityC1
