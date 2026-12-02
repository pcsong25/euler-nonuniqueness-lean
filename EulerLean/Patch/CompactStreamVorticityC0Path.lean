import EulerLean.Euler.CompactStreamVorticityPath
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Compact spatial streams with continuous actual spatial derivatives

Per-slice spatial smoothness, closed-time continuity of the ACTUAL
spatial gradient/Hessian and one common compact scalar carrier suffice
for true stream-vorticity paths. No time derivative or joint time
smoothness, density path, finite norm, or recovery identity is supplied.
-/
noncomputable section
namespace EulerLean.Patch.CompactStreamVorticityC0Path
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal

private theorem support_subset {A E : Type*} [Zero E] {K : Set Plane}
    (hK : IsClosed K) (F : A → Plane → E)
    (hs : ∀ a x, x ∉ K → F a x=0) (a : A) : tsupport (F a) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  exact hx (hs a x hn)

private theorem family_memLp {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Plane} (hK : IsCompact K)
    (F : A → Plane → E) (hF : Continuous (Function.uncurry F))
    (hs : ∀ a x, x ∉ K → F a x=0) (a : A) (p : ENNReal) : MemLp (F a) p volume :=
  (hF.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) (support_subset hK.isClosed F hs a))

private theorem family_continuous_toLp {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Plane} (hK : IsCompact K)
    (F : A → Plane → E) (hF : Continuous (Function.uncurry F))
    (hs : ∀ a x, x ∉ K → F a x=0) {p : ENNReal} [Fact (1≤p)] :
    Continuous (fun a => (family_memLp hK F hF hs a p).toLp (F a)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let FC : C(A × K,E) := ⟨fun q => F q.1 q.2,
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let C : C(A,C(K,E)) := FC.curry
  let I : Plane → ℝ := K.indicator (fun _ => 1)
  have hI : MemLp I p volume :=
    memLp_indicator_const p hK.measurableSet 1 (Or.inr hK.measure_lt_top.ne)
  let m (a : A) := family_memLp hK F hF hs a p
  have hbound (a b : A) : ‖(m a).toLp (F a)-(m b).toLp (F b)‖ ≤
      ‖C a-C b‖*‖hI.toLp I‖ := by
    rw [←MemLp.toLp_sub]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [((m a).sub (m b)).coeFn_toLp,hI.coeFn_toLp] with x hx hIx
    rw [hx,hIx]
    change ‖F a x-F b x‖≤‖C a-C b‖*‖I x‖
    by_cases hxK : x ∈ K
    · have hh := (C a-C b).norm_coe_le_norm (⟨x,hxK⟩ : K)
      change ‖F a x-F b x‖≤‖C a-C b‖ at hh
      simpa only [I,indicator_of_mem hxK,norm_one,mul_one] using hh
    · simp only [hs a x hxK,hs b x hxK,I,indicator_of_notMem hxK,sub_self,norm_zero,mul_zero,le_refl]
  apply continuous_iff_continuousAt.mpr
  intro a
  change Tendsto _ (𝓝 a) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc0 : Continuous (fun b : A => ‖C b-C a‖) := (C.continuous.sub continuous_const).norm
  have hc := (hc0.tendsto a).mul_const ‖hI.toLp I‖
  simp only [sub_self,norm_zero,zero_mul] at hc
  exact squeeze_zero (fun _ => norm_nonneg _) (fun b => hbound b a) hc

private theorem family_uniform_bound {A E : Type*} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set Plane} (hK : IsCompact K)
    (F : A → Plane → E) (hF : Continuous (Function.uncurry F))
    (hs : ∀ a x, x ∉ K → F a x=0) :
    ∃ M ≥ 0, ∀ a, (eLpNorm (F a) 1 volume).toReal+(eLpNorm (F a) ⊤ volume).toReal≤M := by
  obtain ⟨B,hB⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hF.continuousOn
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  let I : Plane → ℝ := K.indicator (fun _ => 1)
  have hI (p : ENNReal) : MemLp I p volume :=
    memLp_indicator_const p hK.measurableSet 1 (Or.inr hK.measure_lt_top.ne)
  have hBound (a : A) (p : ENNReal) (hp : 1≤p) :
      (eLpNorm (F a) p volume).toReal≤C*(eLpNorm I p volume).toReal := by
    let : Fact (1≤p) := ⟨hp⟩
    have hm := family_memLp hK F hF hs a p
    have hn : ‖hm.toLp (F a)‖≤C*‖(hI p).toLp I‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hm.coeFn_toLp,(hI p).coeFn_toLp] with x hx hIx
      rw [hx,hIx]
      by_cases hxK : x∈K
      · have hh := (hB (a,x) ⟨mem_univ _,hxK⟩).trans (le_max_left B 0)
        change ‖F a x‖≤C at hh
        simpa only [I,indicator_of_mem hxK,norm_one,mul_one] using hh
      · simp only [hs a x hxK,I,indicator_of_notMem hxK,norm_zero,mul_zero,le_refl]
    simpa only [Lp.norm_toLp] using hn
  refine ⟨C*((eLpNorm I 1 volume).toReal+(eLpNorm I ⊤ volume).toReal),by positivity,?_⟩
  intro a
  exact (add_le_add (hBound a 1 le_rfl) (hBound a ⊤ le_top)).trans_eq (by ring)

private theorem continuous_slab {T : ℝ} {E : Type*} [TopologicalSpace E]
    {F : ℝ × Plane → E} (hF : ContinuousOn F (Icc (0 : ℝ) T ×ˢ univ)) :
    Continuous (fun p : Icc (0 : ℝ) T × Plane => F (p.1,p.2)) :=
  hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨p.1.property,mem_univ _⟩)

/-- The original scalar carrier also carries its actual spatial derivatives. -/
theorem zero_outside {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsClosed K)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, P (t,x)=0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : Plane} (hx : x∉K) :
    CompactStreamVorticityPath.vorticity P t x=0 ∧ StreamTestDerivatives.streamTest P (t,x)=0 := by
  have hP : tsupport (fun y => P (t,y))⊆K :=
    support_subset hK (fun a : Icc (0 : ℝ) T => fun y => P (a,y))
      (fun a y hy => hs a a.property y hy) ⟨t,ht⟩
  have hD : tsupport (fderiv ℝ (fun y => P (t,y)))⊆K := (tsupport_fderiv_subset ℝ).trans hP
  have hDD : tsupport (fderiv ℝ (fderiv ℝ (fun y => P (t,y))))⊆K :=
    (tsupport_fderiv_subset ℝ).trans hD
  have hd := image_eq_zero_of_notMem_tsupport (fun hm => hx (hD hm))
  have hdd := image_eq_zero_of_notMem_tsupport (fun hm => hx (hDD hm))
  constructor
  · simp only [CompactStreamVorticityPath.vorticity,CompactStreamCanonicalRecovery.vorticity,
      CompactStreamCanonicalRecovery.laplacian_coordinates,hdd,zero_apply,add_zero,zero_div]
  · simp only [StreamTestDerivatives.streamTest,gradient,hd,map_zero,perp_zero]

/-- Every spatial slice remains genuinely smooth; no time regularity enters. -/
theorem smooth_vorticity {T : ℝ} {P : ℝ × Plane → ℝ}
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    {t : ℝ} (ht : t∈Icc (0 : ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞) (CompactStreamVorticityPath.vorticity P t) :=
  CompactStreamCanonicalRecovery.contDiff_vorticity (hP t ht)

/-- Actual spatial Hessian continuity gives closed-time continuity of Delta_x P/(2pi). -/
theorem continuous_vorticity {T : ℝ} {P : ℝ × Plane → ℝ}
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (CompactStreamVorticityPath.vorticity P))
      (Icc (0 : ℝ) T ×ˢ univ) := by
  have h1 := (hH.clm_apply (continuousOn_const (c := (1 : Plane)))).clm_apply (continuousOn_const (c := (1 : Plane)))
  have hi := (hH.clm_apply (continuousOn_const (c := (Complex.I : Plane)))).clm_apply
    (continuousOn_const (c := (Complex.I : Plane)))
  apply ((h1.add hi).div_const (2*Real.pi)).congr
  intro p hp
  exact (congrArg (fun z : ℝ => z/(2*Real.pi))
    (CompactStreamCanonicalRecovery.laplacian_coordinates (fun x => P (p.1,x)) p.2))

/-- Actual spatial-gradient continuity gives closed-time continuity of the original stream field. -/
theorem continuous_field {T : ℝ} {P : ℝ × Plane → ℝ}
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) :
    ContinuousOn (StreamTestDerivatives.streamTest P) (Icc (0 : ℝ) T ×ˢ univ) := by
  change ContinuousOn (fun p : ℝ × Plane =>
    Complex.I*((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (fun x => P (p.1,x)) p.2))) _
  exact (continuousOn_const (c := Complex.I)).mul
    ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn hG)

/-- Genuine memberships at every exponent, including infinity, precede all real norms. -/
theorem memLp_vorticity {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    {t : ℝ} (ht : t∈Icc (0 : ℝ) T) (p : ENNReal) :
    MemLp (CompactStreamVorticityPath.vorticity P t) p volume := by
  have hc : HasCompactSupport (fun x => P (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (support_subset hK.isClosed
      (fun a : Icc (0 : ℝ) T => fun y => P (a,y)) (fun a y hy => hs a a.property y hy) ⟨t,ht⟩)
  exact CompactStreamCanonicalRecovery.memLp_vorticity (hP t ht) hc p

/-- Per-slice recovery retains the original kernel and its physical 2pi normalization. -/
theorem canonical_velocity {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    {t : ℝ} (ht : t∈Icc (0 : ℝ) T) (x : Plane) :
    Integrable (fun y => CompactStreamVorticityPath.vorticity P t y • kernel (x-y)) volume ∧
      canonicalVelocity (CompactStreamVorticityPath.vorticity P t) x=
        StreamTestDerivatives.streamTest P (t,x) := by
  have hc : HasCompactSupport (fun y => P (t,y)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (support_subset hK.isClosed
      (fun a : Icc (0 : ℝ) T => fun y => P (a,y)) (fun a y hy => hs a a.property y hy) ⟨t,ht⟩)
  exact CompactStreamCanonicalRecovery.canonicalVelocity_vorticity (hP t ht) hc x

/-- Actual strong closed-time paths, including top, from joint Hessian C0 and the scalar carrier. -/
theorem continuous_toLp_vorticity {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hP : ∀ t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) {p : ENNReal} [Fact (1≤p)] :
    Continuous (fun t : Icc (0 : ℝ) T =>
      (memLp_vorticity hK hs hP t.property p).toLp (CompactStreamVorticityPath.vorticity P t)) := by
  exact family_continuous_toLp hK (fun t : Icc (0 : ℝ) T => CompactStreamVorticityPath.vorticity P t)
    (continuous_slab (continuous_vorticity hH))
    (fun t x hx => (zero_outside hK.isClosed hs t.property hx).1)

/-- One genuine finite bound for the actual L1/top norm sum on the entire closed slab. -/
theorem uniform_norm_bound {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) :
    ∃M≥0,∀t∈Icc (0 : ℝ) T,(eLpNorm (CompactStreamVorticityPath.vorticity P t) 1 volume).toReal+
      (eLpNorm (CompactStreamVorticityPath.vorticity P t) ⊤ volume).toReal≤M := by
  obtain ⟨M,hM,hB⟩ := family_uniform_bound hK
    (fun t : Icc (0 : ℝ) T => CompactStreamVorticityPath.vorticity P t)
    (continuous_slab (continuous_vorticity hH))
    (fun t x hx => (zero_outside hK.isClosed hs t.property hx).1)
  exact ⟨M,hM,fun t ht => hB ⟨t,ht⟩⟩

/-- The ORIGINAL compact stream field also has genuine strong Lp paths, including infinity. -/
theorem field_paths {T : ℝ} {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ t∈Icc (0 : ℝ) T,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ)) (p : ENNReal) [Fact (1≤p)] :
    ∃h : ∀t∈Icc (0 : ℝ) T,MemLp (fun x => StreamTestDerivatives.streamTest P (t,x)) p volume,
      Continuous (fun t : Icc (0 : ℝ) T => (h t t.property).toLp (fun x => StreamTestDerivatives.streamTest P (t,x))) := by
  let F (t : Icc (0 : ℝ) T) (x : Plane) := StreamTestDerivatives.streamTest P (t,x)
  have hF : Continuous (Function.uncurry F) := continuous_slab (continuous_field hG)
  have hz (t : Icc (0 : ℝ) T) (x : Plane) (hx : x∉K) : F t x=0 :=
    (zero_outside hK.isClosed hs t.property hx).2
  exact ⟨fun t ht => family_memLp hK F hF hz ⟨t,ht⟩ p,family_continuous_toLp hK F hF hz⟩

end EulerLean.Patch.CompactStreamVorticityC0Path
