import EulerLean.Patch.CompactStreamVorticityC0Path
import EulerLean.Euler.PrescribedExteriorRegularFlow

/-!
# Prescribed exterior flows from spatial smoothness and closed-time C0 data

The ORIGINAL drift is K*omega + J grad_x P. Put
sigma=omega+Delta_x P/(2*pi), using the existing literal definition of
the total density. Per-slice spatial smoothness, continuity of the ACTUAL
spatial Hessian on the CLOSED slab, and ONE common compact scalar carrier
derive the added density's genuine strong paths and finite bounds. No
time derivative, joint spacetime smoothness or supplied recovery identity
is needed. Even continuity of the spatial gradient need not be supplied:
the recovered canonical total field has actual joint continuity.

Both original singular rows are integrable BEFORE addition and recovery.
Raw ENNReal triangle estimates have finite right sides BEFORE toReal.
The unchanged canonical interval constructor and continuous-flow theorem
then give the explicit forward/inverse maps for the ORIGINAL drift, an
invertible MP RLF, true initial identity, C1 trajectories, and all
CLOSED-time ODE/inverse identities. Endpoint derivatives are those of
the genuine clamped continuous-flow extension, not arbitrary outside-slab
jets of the prescribed field.

This is an auxiliary prescribed-flow construction. Transport of omega,
the nonlinear Euler equation, contour identification and a replacement
of the frozen named source lemmas are NOT asserted. K has no 1/(2*pi)
factor; the actual added vorticity is Delta_x P/(2*pi).
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorC0RegularFlow

open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport
open scoped Topology ENNReal

theorem memLp_total {T : ℝ} {ω : ℝ → Plane → ℝ} {P : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    {p : ENNReal} {t : ℝ} (ht : t∈Icc (0 : ℝ) T) (hω : MemLp (ω t) p volume) :
    MemLp (PrescribedExteriorRegularFlow.total ω P t) p volume :=
  hω.add (CompactStreamVorticityC0Path.memLp_vorticity hK hs hP ht p)

theorem continuous_total {T : ℝ} {ω : ℝ → Plane → ℝ} {P : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    {p : ENNReal} [Fact (1≤p)]
    (hω : ∀ t∈Icc (0 : ℝ) T,MemLp (ω t) p volume)
    (hc : Continuous (fun t : Icc (0 : ℝ) T => (hω t t.property).toLp (ω t))) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      (memLp_total hK hs hP t.property (hω t t.property)).toLp
        (PrescribedExteriorRegularFlow.total ω P t)) := by
  have hh := hc.add (CompactStreamVorticityC0Path.continuous_toLp_vorticity hK hs hP hH)
  apply hh.congr
  intro t
  exact (MemLp.toLp_add (hω t t.property)
    (CompactStreamVorticityC0Path.memLp_vorticity hK hs hP t.property p)).symm

theorem canonical_total {T : ℝ} {ω : ℝ → Plane → ℝ} {P : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    {t : ℝ} (ht : t∈Icc (0 : ℝ) T)
    (h1 : MemLp (ω t) 1 volume) (h3 : MemLp (ω t) 3 volume) (x : Plane) :
    Integrable (fun y => PrescribedExteriorRegularFlow.total ω P t y • kernel (x-y)) volume ∧
      canonicalVelocity (PrescribedExteriorRegularFlow.total ω P t) x =
        drift ω (StreamTestDerivatives.streamTest P) t x := by
  have hω := integrable_vorticity_smul_kernel h1 h3 x
  have hρ := CompactStreamVorticityC0Path.canonical_velocity hK hs hP ht x
  refine ⟨integrable_vorticity_smul_kernel (memLp_total hK hs hP ht h1)
    (memLp_total hK hs hP ht h3) x,?_⟩
  calc
    _ = canonicalVelocity (ω t) x+
        canonicalVelocity (CompactStreamVorticityPath.vorticity P t) x := by
      change (∫y,(ω t y+CompactStreamVorticityPath.vorticity P t y) • kernel (x-y))=_
      simp_rw [add_smul]
      exact integral_add hω hρ.1
    _ = _ := by rw [hρ.2];rfl

theorem uniform_total_bound {T M : ℝ} {ω : ℝ → Plane → ℝ} {P : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (h1 : ∀ t∈Icc (0 : ℝ) T,MemLp (ω t) 1 volume)
    (hTop : ∀ t∈Icc (0 : ℝ) T,MemLp (ω t) ⊤ volume)
    (hM : ∀ t∈Icc (0 : ℝ) T,(eLpNorm (ω t) 1 volume).toReal+
      (eLpNorm (ω t) ⊤ volume).toReal≤M) :
    ∃N : ℝ,∀t∈Icc (0 : ℝ) T,
      (eLpNorm (PrescribedExteriorRegularFlow.total ω P t) 1 volume).toReal+
      (eLpNorm (PrescribedExteriorRegularFlow.total ω P t) ⊤ volume).toReal≤N := by
  obtain ⟨B,_,hB⟩ := CompactStreamVorticityC0Path.uniform_norm_bound hK hs hH
  have hsum (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (p : ENNReal) (hp : 1≤p)
      (hm : MemLp (ω t) p volume) :
      (eLpNorm (PrescribedExteriorRegularFlow.total ω P t) p volume).toReal≤
        (eLpNorm (ω t) p volume).toReal+
        (eLpNorm (CompactStreamVorticityPath.vorticity P t) p volume).toReal := by
    have hρ := CompactStreamVorticityC0Path.memLp_vorticity hK hs hP ht p
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm.eLpNorm_ne_top,hρ.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hm.aestronglyMeasurable hρ.aestronglyMeasurable hp)
    simpa only [PrescribedExteriorRegularFlow.total,
      ENNReal.toReal_add hm.eLpNorm_ne_top hρ.eLpNorm_ne_top] using hh
  refine ⟨M+B,?_⟩
  intro t ht
  have hh := add_le_add (hsum t ht 1 le_rfl (h1 t ht)) (hsum t ht ⊤ le_top (hTop t ht))
  linarith [hM t ht,hB t ht]

/-- Explicit actual physical maps, with all closed-time ODE and inverse identities. -/
theorem regularFlow {T M : ℝ} (hT : 0<T) {ω : ℝ → Plane → ℝ} {P : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (h1 : ∀ t∈Icc (0 : ℝ) T,MemLp (ω t) 1 volume)
    (h3 : ∀ t∈Icc (0 : ℝ) T,MemLp (ω t) 3 volume)
    (hTop : ∀ t∈Icc (0 : ℝ) T,MemLp (ω t) ⊤ volume)
    (hc1 : Continuous (fun t : Icc (0 : ℝ) T => (h1 t t.property).toLp (ω t)))
    (hc3 : by letI : Fact ((1 : ENNReal)≤3) := ⟨by norm_num⟩
              exact Continuous (fun t : Icc (0 : ℝ) T => (h3 t t.property).toLp (ω t)))
    (hM : ∀ t∈Icc (0 : ℝ) T,(eLpNorm (ω t) 1 volume).toReal+
      (eLpNorm (ω t) ⊤ volume).toReal≤M) :
    let u := drift ω (StreamTestDerivatives.streamTest P)
    let X := IntervalContinuousFlow.forward T u
    let Y := IntervalContinuousFlow.inverse T u
    Flow.IsInvertibleRegularLagrangianFlowOn T u X Y ∧
      (Continuous (fun p : Icc (0 : ℝ) T×Plane => X p.1 p.2) ∧
       Continuous (fun p : Icc (0 : ℝ) T×Plane => Y p.1 p.2)) ∧
      (∀x,ContDiff ℝ 1 (fun t => X t x)) ∧
      (∀x,X 0 x=x) ∧
      ∀t∈Icc (0 : ℝ) T,∀x,HasDerivAt (fun s => X s x) (u t (X t x)) t ∧
        Y t (X t x)=x ∧ X t (Y t x)=x := by
  let : Fact ((1 : ENNReal)≤3) := ⟨by norm_num⟩
  let σ := PrescribedExteriorRegularFlow.total ω P
  have hσ1 := fun t ht => memLp_total hK hs hP ht (h1 t ht)
  have hσ3 := fun t ht => memLp_total hK hs hP ht (h3 t ht)
  have hσT := fun t ht => memLp_total hK hs hP ht (hTop t ht)
  have hσc1 := continuous_total hK hs hP hH h1 hc1
  have hσc3 := continuous_total hK hs hP hH h3 hc3
  obtain ⟨N,hN⟩ := uniform_total_bound hK hs hP hH h1 hTop hM
  obtain ⟨Z,Q,hAux⟩ := IntervalCanonicalRegularFlow.exists_regularLagrangianFlow
    hT hσ1 hσ3 hσc1 hσc3 hσT hN
  have hEq (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (x : Plane) :
      canonicalVelocity (σ t) x=drift ω (StreamTestDerivatives.streamTest P) t x :=
    (canonical_total hK hs hP ht (h1 t ht) (h3 t ht) x).2
  have hFlow : Flow.IsInvertibleRegularLagrangianFlowOn T
      (drift ω (StreamTestDerivatives.streamTest P)) Z Q := by
    refine ⟨hAux.measurable,hAux.inverse_at,?_⟩
    filter_upwards [hAux.trajectories] with x hx
    refine ⟨hx.1,hx.2.1,?_⟩
    filter_upwards [hx.2.2,ae_restrict_mem measurableSet_Ioo] with t hd ht
    rwa [hEq t (Ioo_subset_Icc_self ht) _] at hd
  obtain ⟨hCont,U,hU,A,hA,C,hC,hRange,hSpeed,hMod⟩ :=
    IntervalCanonicalFieldRegularity.source_field_inputs hT.le hσ1 hσ3 hσc1 hσc3 hσT hN
  have huc : ContinuousOn (Function.uncurry (drift ω (StreamTestDerivatives.streamTest P)))
      (Icc 0 T ×ˢ univ) := hCont.congr (fun p hp => (hEq p.1 hp.1 p.2).symm)
  have hus : ∀t∈Icc (0 : ℝ) T,∀x,‖drift ω (StreamTestDerivatives.streamTest P) t x‖≤U := by
    intro t ht x
    rw [←hEq t ht x]
    exact hSpeed t ht x
  have hum : ∀t∈Icc (0 : ℝ) T,∀x y,‖x-y‖≤A →
      ‖drift ω (StreamTestDerivatives.streamTest P) t x-
        drift ω (StreamTestDerivatives.streamTest P) t y‖≤C*Osgood.osgoodModulus A ‖x-y‖ := by
    intro t ht x y hxy
    rw [←hEq t ht x,←hEq t ht y]
    exact hMod t ht x y hxy
  have hrange : 1+2*U*T≤A := hRange.le
  exact ⟨IntervalContinuousFlow.regularLagrangianFlow hT hU hA hC hrange huc hus hum hFlow,
    IntervalContinuousFlow.continuous_forward_inverse hT hU hA hC hrange huc hus hum,
    IntervalContinuousFlow.contDiff_forward hT hU hA hC hrange huc hus hum,
    IntervalContinuousFlow.forward_zero hT hU hA hC hrange huc hus hum,
    fun t ht x => ⟨IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hrange huc hus hum ht x,
      IntervalContinuousFlow.inverse_identities hT hU hA hC hrange huc hus hum ht x⟩⟩

end EulerLean.Patch.PrescribedExteriorC0RegularFlow
