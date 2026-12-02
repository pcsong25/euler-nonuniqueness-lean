import EulerLean.Patch.PrescribedPatchC0RelativePrimitive
import EulerLean.Euler.PrescribedPatchUniqueness

/-!
# Genuine uniform work rates for a closed-C0 prescribed exterior

The original exterior is J grad_x P. Actual closed spatial-Hessian
continuity, spatially smooth slices and ONE compact scalar carrier derive
a true uniform bound for its actual spatial derivative. Original flows
and exact SAME-data transport derive all relative memberships, supports,
circulation and canonical CZ inputs. No exterior derivative norm, energy
law or time jet is supplied. Only spatial smoothness of P is used in the
unchanged genuine rough work identity. Constants may depend on the fixed
initial datum and exterior, but are fixed before every time and finite q.
Unit physical time is retained;
no nonlinear flow existence, endpoint raw time jet or joint time infinity
is asserted by this work-rate consumer.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedPatchC0UniquenessRate
open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport PrescribedPatchEnergyGradient
open scoped Topology ENNReal

theorem exterior_derivative_bound {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hP : ∀t∈Icc (0 : ℝ) 1,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ∃A≥0,∀t∈Icc (0 : ℝ) 1,∀x,
      ‖fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y)) x‖≤A := by
  let J : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
    (ContinuousLinearMap.mul ℝ Plane Complex.I).comp
      (InnerProductSpace.toDual ℝ Plane).symm.toLinearIsometry.toContinuousLinearMap
  have hD (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) (x : Plane) :
      fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y)) x=
        J.comp (fderiv ℝ (fderiv ℝ (fun y => P (t,y))) x) := by
    have he : (fun y => StreamTestDerivatives.streamTest P (t,y))=
        J ∘ fderiv ℝ (fun y => P (t,y)) := rfl
    rw [he]
    exact (J.hasFDerivAt.comp x
      ((((contDiff_infty_iff_fderiv.mp (hP t ht)).2).differentiable (by simp)) x).hasFDerivAt).fderiv
  have hC : ContinuousOn (fun p : ℝ × Plane =>
      fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (p.1,y)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    apply (continuousOn_const.clm_comp hH).congr
    intro p hp
    exact hD p.1 hp.1 p.2
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hC.mono (prod_mono subset_rfl (subset_univ K)))
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro t ht x
  by_cases hx : x∈K
  · exact (hA (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
  · have hS : tsupport (fun y => StreamTestDerivatives.streamTest P (t,y))⊆K := by
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hn
      exact hy ((CompactStreamVorticityC0Path.zero_outside hK.isClosed hs ht hn).2)
    have hFD : tsupport (fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y)))⊆K :=
      (tsupport_fderiv_subset ℝ).trans hS
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hFD hh)),norm_zero]
    exact le_max_right _ _

theorem uniform_work_bound_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hP : ∀t∈Icc (0 : ℝ) 1,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume) :
    ∃(hF : StrongLpPath (fun t => RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t)
        (fun x => StreamTestDerivatives.streamTest P (t,x))) 2 (by norm_num) volume)
      (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
        2 (by norm_num) volume),
      (∀t (ht : t∈Icc (0 : ℝ) 1),
        (hw.memLp t ht).toLp (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)=
          PrescribedPatchRelativeEnergy.primitive hF t) ∧
      ∃A C W : ℝ,0≤A ∧ 0≤C ∧ 0≤W ∧
        (∀t∈Icc (0 : ℝ) 1,
          (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume).toReal≤W) ∧
        ∀t∈Icc (0 : ℝ) 1,∀q : ℝ,3≤q →
          |PrescribedPatchRelativeEnergy.work hF t|≤2*(C*q*
            (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^(2-2/q)*
            (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) ⊤ volume).toReal^(2/q)+
            A*(eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^2) := by
  obtain ⟨hF,hw,hPrim⟩ := PrescribedPatchC0RelativePrimitive.primitive_of_flows hK hs hG
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  obtain ⟨_,_,⟨R,_,hS⟩,hmass⟩ := PrescribedPatchC0Regularity.relative_strongLp_two hK hs hG
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc
  obtain ⟨A,hA,hDA⟩ := exterior_derivative_bound hK hs hP hH
  obtain ⟨W,hW,hTW⟩ := PrescribedPatchUniqueness.relative_top_bound
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop
  let C := RieszLpBounds.largeQConstant*UniformBoundedLp.bound ν
  have hC : 0≤C := mul_nonneg RieszLpBounds.largeQConstant_pos.le (UniformBoundedLp.bound_pos ν).le
  refine ⟨hF,hw,hPrim,A,C,W,hA,hC,hW,hTW,?_⟩
  intro t ht q hq
  have h₁1 := Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht
  have h₁T := Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht
  have h₂1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  have hcP : HasCompactSupport (fun x => P (t,x)) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hs t ht x hn)
  let J := fun x => RieszGradientL2.applyFunction (CanonicalRelativeWork.memLp_two h₁1.1 h₁T.1) x+
    fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y)) x
  let w := fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x
  have hCorr := PrescribedPatchWorkIdentity.correction_work h₁1.1 h₁T.1 h₂1 h₂T
    (hmass t ht) (hS t ht).1 (hS t ht).2 (hP t ht) hcP
  have hWork : PrescribedPatchRelativeEnergy.work hF t=
      -2*(∫x,inner ℝ (w x) (J x (w x))) := by
    have hp : (hw.memLp t ht).toLp w=PrescribedPatchRelativeEnergy.primitive hF t := hPrim t ht
    rw [PrescribedPatchRelativeEnergy.work,PrescribedPatchRelativeEnergy.rhs,
      PrescribedPatchFlux.rhsClass,projIcc_of_mem zero_le_one ht,←hp]
    exact hCorr.2
  have hJ := UniformBoundedLp.canonical_gradient_bound h₁1.1 h₁T.1 q hq
  have hNν : UniformBoundedLp.bound (ω₁ t)=UniformBoundedLp.bound ν := by
    unfold UniformBoundedLp.bound
    rw [h₁1.2,h₁T.2]
  rw [hNν] at hJ
  have hTopW : MemLp w ⊤ volume :=
    (memLp_top_canonicalVelocity_of_memLp_one_top h₁1.1 h₁T.1).sub
      (memLp_top_canonicalVelocity_of_memLp_one_top h₂1 h₂T)
  have hDV : AEStronglyMeasurable
      (fderiv ℝ (fun y => StreamTestDerivatives.streamTest P (t,y))) volume :=
    (contDiff_infty_iff_fderiv.mp (ConvectionIntegration.contDiff_streamTest (hP t ht))).2.continuous.aestronglyMeasurable
  have hSplit := PrescribedPatchRateBound.split_work_bound (by linarith : 1<q)
    hJ.1 hDV (hw.memLp t ht) hTopW (Eventually.of_forall (hDA t ht))
  rw [hWork,abs_mul,abs_of_nonpos (by norm_num : (-2 : ℝ)≤0),neg_neg]
  apply mul_le_mul_of_nonneg_left (hSplit.2.trans ?_) (by norm_num)
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right hJ.2 (by positivity)

end EulerLean.Patch.PrescribedPatchC0UniquenessRate
