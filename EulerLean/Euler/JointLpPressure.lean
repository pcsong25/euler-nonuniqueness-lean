import EulerLean.Euler.JointPressure
import EulerLean.Euler.CanonicalLpPressure
import EulerLean.Foundation.JointRepresentativeFiniteLp

/-! Actual finite-Lr joint-pressure construction.
The measurable time extension is the existing literal zero extension;
product-Lr membership is derived from the actual continuous pressure class
path and its genuine joint representative. The original strong L1/Lp and
canonical relation supply the velocity path at a FIXED exponent above two.
No momentum or original distribution-pressure gauge conclusion is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.JointLpPressure
open Set Filter MeasureTheory PressureClassContinuity
open scoped ENNReal Topology

private theorem memLp_extend_spacetime {p:ℝ≥0∞} {U:Time×Plane→ℝ}
    (hU:MemLp U p ((volume.comap (Subtype.val:Time→ℝ)).prod (volume:Measure Plane))) :
    MemLp (JointPressure.extend U) p WeakEquation.spacetimeVolume := by
  have := JointPressure.finite_timeMeasure
  have ht : MeasurePreserving (Subtype.val:Time→ℝ)
      (volume.comap Subtype.val) (volume.restrict (Icc (0:ℝ) 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hm : MeasurePreserving JointPressure.timeEmbedding
      ((volume.comap (Subtype.val:Time→ℝ)).prod (volume:Measure Plane))
      (((volume:Measure ℝ).restrict (Icc (0:ℝ) 1)).prod (volume:Measure Plane)) :=
    ht.prod (MeasurePreserving.id _)
  have heq : (JointPressure.extend U) ∘ JointPressure.timeEmbedding=U :=
    funext (JointPressure.measurableEmbedding_timeEmbedding.injective.extend_apply
      U (fun _=>0))
  have hcomp : MemLp ((JointPressure.extend U) ∘ JointPressure.timeEmbedding) p
      ((volume.comap (Subtype.val:Time→ℝ)).prod (volume:Measure Plane)) := by
    rw [heq]
    exact hU
  have h : MemLp (JointPressure.extend U) p
      (((volume:Measure ℝ).restrict (Icc (0:ℝ) 1)).prod (volume:Measure Plane)) := by
    rw [←hm.map_eq]
    exact JointPressure.measurableEmbedding_timeEmbedding.memLp_map_measure_iff.mpr hcomp
  rwa [Flow.spacetimeVolume_eq_restrictedTime_prod,restrict_Ioo_eq_restrict_Icc]

private theorem exists_joint_pressure {r:ℝ} (hr:1<r)
    {u:ℝ→Plane→Plane} {hp2:1≤ENNReal.ofReal (2*r)}
    (hu:StrongLpPath u (ENNReal.ofReal (2*r)) hp2 volume) :
    let hp:1≤ENNReal.ofReal r:=one_le_ofReal_of_one_lt hr
    letI : Fact (1≤ENNReal.ofReal r) := ⟨hp⟩
    ∃P:ℝ→Plane→ℝ,
      StronglyMeasurable (Function.uncurry P) ∧
      MemLp (Function.uncurry P) (ENNReal.ofReal r) WeakEquation.spacetimeVolume ∧
      LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
      StrongLpPath P (ENNReal.ofReal r) hp volume ∧
      (∀t:ℝ,t∉Icc (0:ℝ) 1→∀x:Plane,P t x=0) ∧
      ∀(t:ℝ)(ht:t∈Icc (0:ℝ) 1),
        (P t =ᵐ[volume] (CanonicalLpPressure.pressure hr (hu.memLp t ht):Plane→ℝ)) ∧
        MemLp (P t) (ENNReal.ofReal r) volume ∧
        (eLpNorm (P t) (ENNReal.ofReal r) volume).toReal≤
          4*(RieszLpBounds.finiteConstant r/(2*Real.pi))*
            (eLpNorm (u t) (ENNReal.ofReal (2*r)) volume).toReal^2 ∧
        ∀ψ:Plane→ℝ,ContDiff ℝ (⊤:ℕ∞) ψ→HasCompactSupport ψ→
          Integrable (fun x=>P t x*Laplacian.laplacian ψ x) volume ∧
          Integrable (fun x=>fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) volume ∧
          (∫x:Plane,P t x*Laplacian.laplacian ψ x)=
            -(∫x:Plane,fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) := by
  let hp:1≤ENNReal.ofReal r:=one_le_ofReal_of_one_lt hr
  let : Fact (1≤ENNReal.ofReal r) := ⟨hp⟩
  have := JointPressure.finite_timeMeasure
  have hp0:ENNReal.ofReal r≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hr))
  let Q (t:Time) := CanonicalLpPressure.pressure hr (hu.memLp t t.2)
  have hc:Continuous Q:=CanonicalLpPressure.continuous_pressure hr hu
  obtain ⟨U,hU,hsection⟩:=hc.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
  have hpath:MemLp Q (ENNReal.ofReal r) (volume.comap (Subtype.val:Time→ℝ)) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUr:=JointRepresentativeFiniteLp.memLp_prod_of_ae_eq_sections hp0 ENNReal.ofReal_ne_top
    hpath hU.aestronglyMeasurable (Eventually.of_forall hsection)
  let P:ℝ→Plane→ℝ:=fun t x=>JointPressure.extend U (t,x)
  have hPm:StronglyMeasurable (Function.uncurry P):=JointPressure.stronglyMeasurable_extend hU
  have hPr:MemLp (Function.uncurry P) (ENNReal.ofReal r) WeakEquation.spacetimeVolume:=
    memLp_extend_spacetime hUr
  have : IsLocallyFiniteMeasure WeakEquation.spacetimeVolume := by
    unfold WeakEquation.spacetimeVolume
    infer_instance
  have hPlocal:LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab:=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hPr.locallyIntegrable hp)
  have hPt (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      P t =ᵐ[volume] (CanonicalLpPressure.pressure hr (hu.memLp t ht):Plane→ℝ) := by
    have he:P t=(fun x=>U (⟨t,ht⟩,x)):=funext (JointPressure.extend_apply U ht)
    rw [he]
    exact hsection ⟨t,ht⟩
  have hm (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : MemLp (P t) (ENNReal.ofReal r) volume:=
    (Lp.memLp (CanonicalLpPressure.pressure hr (hu.memLp t ht))).ae_eq (hPt t ht).symm
  have hClass (t:Time) : (hm t t.2).toLp (P t)=Q t := by
    apply Lp.ext
    filter_upwards [(hm t t.2).coeFn_toLp,hPt t t.2] with x hmx hx
    rw [hmx,hx]
  have hStrong:StrongLpPath P (ENNReal.ofReal r) hp volume:=
    ⟨hm,hc.congr (fun t=>(hClass t).symm)⟩
  refine ⟨P,hPm,hPr,hPlocal,hStrong,fun t ht x=>JointPressure.extend_eq_zero U ht x,?_⟩
  intro t ht
  have hProp:=CanonicalLpPressure.pressure_properties hr (hu.memLp t ht)
  refine ⟨hPt t ht,hm t ht,?_,?_⟩
  · rw [eLpNorm_congr_ae (hPt t ht)]
    simpa only [Lp.norm_def] using hProp.1
  · intro ψ hψ hcψ
    have hTest:=hProp.2 ψ hψ hcψ
    have heq:(fun x=>P t x*Laplacian.laplacian ψ x)=ᵐ[volume]
        (fun x=>CanonicalLpPressure.pressure hr (hu.memLp t ht) x*Laplacian.laplacian ψ x) := by
      filter_upwards [hPt t ht] with x hx
      rw [hx]
    exact ⟨hTest.1.congr heq.symm,hTest.2.1,(integral_congr_ae heq).trans hTest.2.2⟩

theorem canonical_exists_joint_pressure {p:ℝ} (hp:1<p)
    {ω:ℝ→Plane→ℝ} {u:ℝ→Plane→Plane}
    (h1:StrongLpPath ω 1 le_rfl volume)
    (hpω:StrongLpPath ω (ENNReal.ofReal p) (one_le_ofReal_of_one_lt hp) volume)
    (hcanonical:IsCanonicalVelocity ω u) :
    let r:=(min p (3/2:ℝ)+1)/2
    ∃hr:1<r,∃P:ℝ→Plane→ℝ,
      StronglyMeasurable (Function.uncurry P) ∧
      MemLp (Function.uncurry P) (ENNReal.ofReal r) WeakEquation.spacetimeVolume ∧
      LocallyIntegrableOn (Function.uncurry P) WeakEquation.spacetimeSlab ∧
      StrongLpPath P (ENNReal.ofReal r) (one_le_ofReal_of_one_lt hr) volume ∧
      (∀t:ℝ,t∉Icc (0:ℝ) 1→∀x:Plane,P t x=0) ∧
      ∀t∈Icc (0:ℝ) 1,∀ψ:Plane→ℝ,
        ContDiff ℝ (⊤:ℕ∞) ψ→HasCompactSupport ψ→
          Integrable (fun x=>P t x*Laplacian.laplacian ψ x) volume ∧
          Integrable (fun x=>fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) volume ∧
          (∫x:Plane,P t x*Laplacian.laplacian ψ x)=
            -(∫x:Plane,fderiv ℝ (fderiv ℝ ψ) x (u t x) (u t x)) := by
  let a:=min p (3/2:ℝ)
  let r:=(a+1)/2
  have ha:1<a:=lt_min hp (by norm_num)
  have hr:1<r:=by dsimp only [r]; linarith
  have h2r:2*r=a+1:=by dsimp only [r]; ring
  have hu:StrongLpPath u (ENNReal.ofReal (2*r))
      (one_le_ofReal_of_one_lt (hr.trans (by linarith : r<2*r))) volume := by
    simpa only [h2r] using
      (CanonicalGlobalLpContinuity.strongLpPath hp h1 hpω hcanonical)
  obtain ⟨P,hPm,hPr,hPlocal,hStrong,hOutside,hAll⟩:=exists_joint_pressure hr hu
  refine ⟨hr,P,hPm,hPr,hPlocal,hStrong,hOutside,?_⟩
  intro t ht ψ hψ hc
  exact (hAll t ht).2.2.2 ψ hψ hc

end EulerLean.Euler.JointLpPressure
