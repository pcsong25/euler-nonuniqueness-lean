import EulerLean.Patch.PrescribedPatchC0Uniqueness
import EulerLean.Euler.IntervalPrescribedPatchUniqueness

/-!
# Actual prescribed-patch C0 uniqueness on every nonnegative physical interval

The SAME original fields and maps on [0,T] are retained. For positive T,
use the existing literal normalized density T*omega(T*s), scalar stream
T*P(T*s,x), transport and joint-measure adapters. Actual spatial gradient
and Hessian scaling use ONLY the smooth original slice at a CLOSED
physical time. Their true closed joint C0 and common scalar carrier
transfer along the continuous time-scaling map; no outside-slab time
regularity or compact spacetime support is imposed.

The normalized velocity identity is proved ONLY at normalized closed
times. The actual normalized RLF retains its original measurability,
MP inverses and common conull AC labels; the identity transfers its AE
INTERIOR ODE locally. No false all-real-time velocity identity, endpoint
jet, time-infinity, normalized-flow or uniqueness certificate is assumed.
The zero-duration case uses the actual initial flow identity and exact
transport directly. The result is every original closed-time AE density
equality and every-point canonical equality for the auxiliary SAME-datum
comparison, not a main Euler producer or two finite-history identification.
-/

noncomputable section
namespace EulerLean.Patch.IntervalPrescribedPatchC0Uniqueness
open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport IntervalPrescribedPatchUniqueness
open scoped Topology ENNReal

theorem gradient_stream {T : ℝ} (hT : 0<T) {P : ℝ × Plane → ℝ}
    (hP : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) (x : Plane) :
    fderiv ℝ (fun y => stream T P (s,y)) x=T • fderiv ℝ (fun y => P (T*s,y)) x := by
  exact fderiv_const_mul
    ((hP (T*s) (Flow.normalizedTime hT ⟨s,hs⟩).property).differentiable (by simp) x) T

theorem hessian_stream {T : ℝ} (hT : 0<T) {P : ℝ × Plane → ℝ}
    (hP : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) (x : Plane) :
    fderiv ℝ (fderiv ℝ (fun y => stream T P (s,y))) x=
      T • fderiv ℝ (fderiv ℝ (fun y => P (T*s,y))) x := by
  have he : fderiv ℝ (fun y => stream T P (s,y))=
      fun y => T • fderiv ℝ (fun z => P (T*s,z)) y :=
    funext (gradient_stream hT hP s hs)
  rw [he]
  exact fderiv_const_smul
    ((((contDiff_infty_iff_fderiv.mp (hP (T*s) (Flow.normalizedTime hT ⟨s,hs⟩).property)).2).differentiable
      (by simp)) x) T

theorem streamTest_stream_closed {T : ℝ} (hT : 0<T) {P : ℝ × Plane → ℝ}
    (hP : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) (x : Plane) :
    StreamTestDerivatives.streamTest (stream T P) (s,x)=
      T • StreamTestDerivatives.streamTest P (T*s,x) := by
  unfold StreamTestDerivatives.streamTest gradient
  rw [gradient_stream hT hP s hs x,map_smul,perp_real_smul]

theorem normalized_stream_data {T : ℝ} (hT : 0<T) {P : ℝ × Plane → ℝ} {K : Set Plane}
    (hs : ∀t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) :
    (∀s∈Icc (0 : ℝ) 1,∀x∉K,stream T P (s,x)=0) ∧
      (∀s∈Icc (0 : ℝ) 1,ContDiff ℝ (⊤ : ℕ∞) (fun x => stream T P (s,x))) ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => stream T P (p.1,x)) p.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => stream T P (p.1,x))) p.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hc : Continuous (fun p : ℝ × Plane => (T*p.1,p.2)) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hmap : MapsTo (fun p : ℝ × Plane => (T*p.1,p.2))
      (Icc (0 : ℝ) 1 ×ˢ univ) (Icc (0 : ℝ) T ×ˢ univ) :=
    fun p hp => ⟨(Flow.normalizedTime hT ⟨p.1,hp.1⟩).property,mem_univ _⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro s hst x hx
    change T*P (T*s,x)=0
    rw [hs (T*s) (Flow.normalizedTime hT ⟨s,hst⟩).property x hx,mul_zero]
  · intro s hst
    exact contDiff_const.mul (hP (T*s) (Flow.normalizedTime hT ⟨s,hst⟩).property)
  · apply ((hG.comp hc.continuousOn hmap).const_smul T).congr
    intro p hp
    exact gradient_stream hT hP p.1 hp.1 p.2
  · apply ((hH.comp hc.continuousOn hmap).const_smul T).congr
    intro p hp
    exact hessian_stream hT hP p.1 hp.1 p.2

theorem normalize_flow {T : ℝ} (hT : 0<T) {ω : ℝ → Plane → ℝ} {P : ℝ × Plane → ℝ}
    (hP : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω (StreamTestDerivatives.streamTest P)) X Y) :
    Flow.IsInvertibleRegularLagrangianFlow
      (drift (density T ω) (StreamTestDerivatives.streamTest (stream T P)))
      (Flow.normalizedMap T X) (Flow.normalizedMap T Y) := by
  have hh := hflow.normalize hT
  refine ⟨hh.measurable,hh.inverse_at,?_⟩
  filter_upwards [hh.trajectories] with x hx
  refine ⟨hx.1,hx.2.1,?_⟩
  filter_upwards [hx.2.2,ae_restrict_mem measurableSet_Ioo] with s hd hs
  have hsC : s∈Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have he : Flow.normalizedVelocity T (drift ω (StreamTestDerivatives.streamTest P)) s
      (Flow.normalizedMap T X s x)=
      drift (density T ω) (StreamTestDerivatives.streamTest (stream T P)) s
        (Flow.normalizedMap T X s x) := by
    simp only [Flow.normalizedVelocity,drift,canonical_density,streamTest_stream_closed hT hP s hsC,
      smul_add]
  exact hd.congr_deriv he

theorem density_eq_of_flows {T : ℝ} (hT : 0≤T) {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransportOn T ω₁ ν X₁) (htransport₂ : Flow.ExactTransportOn T ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    ∀t∈Icc (0 : ℝ) T,ω₁ t=ᵐ[volume]ω₂ t ∧ canonicalVelocity (ω₁ t)=canonicalVelocity (ω₂ t) := by
  by_cases hz : T=0
  · subst T
    have hInit₁ : ω₁ 0=ᵐ[volume]ν := by
      filter_upwards [hflow₁.trajectories,htransport₁ 0 (by simp)] with x hx htr
      simpa only [hx.2.1] using htr
    have hInit₂ : ω₂ 0=ᵐ[volume]ν := by
      filter_upwards [hflow₂.trajectories,htransport₂ 0 (by simp)] with x hx htr
      simpa only [hx.2.1] using htr
    intro t ht
    have ht0 : t=0 := le_antisymm ht.2 ht.1
    subst t
    have he := hInit₁.trans hInit₂.symm
    refine ⟨he,?_⟩
    funext x
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
  · have hTpos : 0<T := lt_of_le_of_ne hT (Ne.symm hz)
    have hPN := normalized_stream_data hTpos hs hP hG hH
    have hn₁ := normalize_flow hTpos hP hflow₁
    have hn₂ := normalize_flow hTpos hP hflow₂
    have ht₁ := IntervalPrescribedPatchUniqueness.normalize_transport hTpos htransport₁
    have ht₂ := IntervalPrescribedPatchUniqueness.normalize_transport hTpos htransport₂
    have hνN : HasCompactSupport (T • ν) := hc.smul_left (f := fun _ => T)
    have hh := PrescribedPatchC0Uniqueness.density_eq_of_flows hK hPN.1 hPN.2.1 hPN.2.2.1 hPN.2.2.2
      hn₁ hn₂ ht₁ ht₂ (h1.const_smul T) (hTop.const_smul T) hνN
      (IntervalPrescribedPatchUniqueness.normalize_joint hTpos hω₁)
      (IntervalPrescribedPatchUniqueness.normalize_joint hTpos hω₂)
    intro t ht
    have hst : t/T∈Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hTpos.le,(div_le_one hTpos).mpr ht.2⟩
    have hclock : T*(t/T)=t := by field_simp
    have he : ω₁ t=ᵐ[volume]ω₂ t := by
      filter_upwards [(hh (t/T) hst).1] with x hx
      change T*ω₁ (T*(t/T)) x=T*ω₂ (T*(t/T)) x at hx
      rw [hclock] at hx
      exact mul_left_cancel₀ hTpos.ne' hx
    refine ⟨he,?_⟩
    funext x
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]

end EulerLean.Patch.IntervalPrescribedPatchC0Uniqueness
