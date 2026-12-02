import EulerLean.Patch.TriggeredHierarchyInitialCarrier

/-!
# One positive macro prefix for every real angle of the SAME triggered family

The finite signed Lp triangle inequality and genuine translation invariance
bound the ORIGINAL initial L1-plus-Lq norms independently of ALL centers.
No compact parameter interval, periodic family choice or angle continuity
is used. The existing actual initial-carrier theorem uses size2 ONLY for
lower quiet disks, and the true fixed central-state norm for the top.

Given the SAME original family and proved TagData, actual norm conservation
and the existing active carrier barrier give ONE explicit positive physical
time, common to every real angle. The actual all-label canonical reference
then gives moving closed3/4-radius carriers and essential OPEN macro balls.
No new family, clock, phase, current norm or future carrier is assumed.
This is finite-cutoff short-time initialization, not a nonexit theorem.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1
open Set Filter MeasureTheory Euler Vortex TriggeredHierarchyInitialData
open QuietHierarchyEulerParameterFamily (Indices Parameters radii strengths)
open TriggeredHierarchyEulerParameterFamily (TagData tag)
open scoped Topology ENNReal

private theorem finite_norm_bound {J : Type*} (s : Finset J) (η Γ : J → ℝ)
    (c : J → Plane) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (TranslatedDiskLp.finiteDensity s η Γ c) p volume).toReal ≤
      ∑ j ∈ s, |Γ j| * (eLpNorm (DiskDensity.density (η j)) p volume).toReal := by
  classical
  let f := fun j => Γ j • TranslatedDiskLp.density (η j) (c j)
  have hTr (j : J) : eLpNorm (TranslatedDiskLp.density (η j) (c j)) p volume =
      eLpNorm (DiskDensity.density (η j)) p volume :=
    eLpNorm_comp_measurePreserving (DiskDensity.memLp_density (η j) p).aestronglyMeasurable
      (measurePreserving_add_right volume (-c j))
  have hEq : TranslatedDiskLp.finiteDensity s η Γ c = ∑ j ∈ s, f j := by
    funext x
    simp only [TranslatedDiskLp.finiteDensity,Finset.sum_apply,f,Pi.smul_apply,smul_eq_mul]
  have hSum := eLpNorm_sum_le (s := s)
    (fun j _ => ((TranslatedDiskLp.memLp (η j) (c j) p).const_smul (Γ j)).aestronglyMeasurable) hp
  have hFinite : (∑ j ∈ s, eLpNorm (f j) p volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ =>
      ((TranslatedDiskLp.memLp (η j) (c j) p).const_smul (Γ j)).eLpNorm_ne_top
  have hReal := ENNReal.toReal_mono hFinite hSum
  rw [←hEq] at hReal
  refine hReal.trans_eq ?_
  rw [ENNReal.toReal_sum (fun j _ => ((TranslatedDiskLp.memLp (η j) (c j) p).const_smul (Γ j)).eLpNorm_ne_top)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [eLpNorm_const_smul,hTr,ENNReal.toReal_mul]
  rw [toReal_enorm,Real.norm_eq_abs]


variable {q L B : ℝ} {N : ℕ} (p : Parameters q L B N) (v : VortexState)

/-- A finite signed triangle bound is independent of every disk center,
so this ONE original-data norm bound holds for ALL real angles. -/
theorem initial_norm_bound (hq : 3 ≤ q) :
    ∃ M ≥ 0, ∀ ψ : ℝ,
      (eLpNorm (initial q L B p v ψ) 1 volume).toReal +
      (eLpNorm (initial q L B p v ψ) (ENNReal.ofReal q) volume).toReal ≤ M := by
  let b := fun (r : ℝ≥0∞) => ∑ j : Indices N,
    |strengths q L j| * (eLpNorm (DiskDensity.density (radii q L j)) r volume).toReal
  have hb (r : ℝ≥0∞) : 0 ≤ b r :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  refine ⟨b 1 + b (ENNReal.ofReal q),add_nonneg (hb _) (hb _),fun ψ => ?_⟩
  exact add_le_add
    (finite_norm_bound Finset.univ (radii q L) (strengths q L) (centers q L B p v ψ) le_rfl)
    (finite_norm_bound Finset.univ (radii q L) (strengths q L) (centers q L B p v ψ)
      (one_le_ofReal_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq)))

/-- The SAME selected original family has ONE positive physical macro prefix,
common to ALL real initial angles. No new evolution or map is chosen. -/
theorem common_prefix {δ : ℝ} {hq₁ : 1 < q}
    (hq : 3 ≤ q) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hb : ∀ n : ℕ, B * Scales.ReferenceBox.width q L n < 1/16)
    (hMargin : ∀ n : ℕ, Scales.a q L n + max 2 ‖ConfigurationField.centralState v.1 v.2‖ *
      Scales.d q L n ≤ δ * Scales.R L n / 2)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (initial q L B p v ψ)}
    (he : TagData p v e) :
    ∃ M ≥ 0,
      (∀ ψ : ℝ, (eLpNorm (initial q L B p v ψ) 1 volume).toReal +
        (eLpNorm (initial q L B p v ψ) (ENNReal.ofReal q) volume).toReal ≤ M) ∧
      0 < QuietHierarchyInitialCarrier.prefixTime q L δ M N ∧
      QuietHierarchyInitialCarrier.prefixTime q L δ M N ≤ 1 ∧
      (∀ ψ (n : Fin (N+1)) i x,
        x ∉ Metric.closedBall (Scales.R L n : Plane) (δ * Scales.R L n / 2) →
        initialTag q L B p v ψ (n,i) x = 0) ∧
      ∀ ψ : ℝ, ∀ t ∈ Icc (0 : ℝ) (QuietHierarchyInitialCarrier.prefixTime q L δ M N),
        ∀ (n : Fin (N+1)) (i : Fin 4),
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
            (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
            (3 * δ * Scales.R L n / 4) → tag p v e ψ (n,i) t x = 0) ∧
          SourceEssentialSupport.essentialSupport (tag p v e ψ (n,i) t) ⊆ Metric.ball
            (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
            (δ * Scales.R L n) := by
  obtain ⟨M,hM,hBound⟩ := initial_norm_bound p v hq
  let U := (kernelConjugateConstant q + 1) * M
  let t0 := QuietHierarchyInitialCarrier.prefixTime q L δ M N
  have hU : 0 ≤ U :=
    mul_nonneg (add_nonneg (kernelConjugateConstant_nonneg q) zero_le_one) hM
  have hDen : 0 < 8 * (U+1) := by positivity
  have ht0 : 0 < t0 := lt_min zero_lt_one
    (div_pos (mul_pos hδ (Scales.R_pos L N)) hDen)
  have ht01 : t0 ≤ 1 := min_le_left _ _
  have hTime : 8 * (U+1) * t0 ≤ δ * Scales.R L N := by
    have hh := (le_div_iff₀ hDen).mp (min_le_right 1 (δ * Scales.R L N / (8 * (U+1))))
    exact (mul_comm _ _).le.trans hh
  have hSmall (n : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t0) :
      2 * (U*t) ≤ δ * Scales.R L n / 4 := by
    have hRadius := mul_le_mul_of_nonneg_left
      (StoppedHierarchySeparation.radius_antitone hL (Nat.le_of_lt_succ n.isLt)) hδ.le
    have hUt := mul_le_mul_of_nonneg_left ht.2 hU
    nlinarith only [hTime,hRadius,hUt,ht0.le]
  refine ⟨M,hM,hBound,ht0,ht01,TriggeredHierarchyInitialCarrier.initial_carrier p v hb hMargin,?_⟩
  intro ψ t ht n i
  have hFlow := (he ψ).1
  have hTr := (he ψ).2.1
  have h1 : MemLp (initial q L B p v ψ) 1 volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hTop : MemLp (initial q L B p v ψ) ⊤ volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hQ : MemLp (initial q L B p v ψ) (ENNReal.ofReal q) volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hSpeed (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖canonicalVelocity ((e ψ).vorticity s) x‖ ≤ U := by
    have hc1 := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow hTr h1 s hs
    have hcQ := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow hTr hQ s hs
    apply norm_canonicalVelocity_le_of_norms_le
      (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hq) hc1.1 hcQ.1
    simpa only [hc1.2,hcQ.2] using hBound ψ
  have hRef := TransportedCanonicalReference.bounds zero_lt_one
    (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hq) hFlow hTr h1 hTop (hBound ψ)
  have hR : 0 < δ * Scales.R L n := mul_pos hδ (Scales.R_pos L n)
  have hLocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t0) :
      δ * Scales.R L n / 2 + U*t < δ * Scales.R L n ∧
      δ * Scales.R L n / 2 + U*t + U*t ≤ 3 * δ * Scales.R L n / 4 := by
    have hh := hSmall n t ht
    constructor <;> nlinarith only [hR,hh]
  have hFixed := ShortTimeTransportCarrier.fixed_carrier
    (ρ := δ * Scales.R L n / 2) (R := δ * Scales.R L n) (c := (Scales.R L n : Plane))
    hFlow ((he ψ).2.2.2.2 (n,i)).1 ⟨ht0.le,ht01⟩
    ⟨(half_pos hR).le,half_lt_self hR⟩ hU
    (Eventually.of_forall fun x hx => TriggeredHierarchyInitialCarrier.initial_carrier p v hb hMargin ψ n i x hx)
    (fun s hs x _ => hSpeed s ⟨hs.1,hs.2.trans ht01⟩ x)
    (hLocal t0 ⟨ht0.le,le_rfl⟩).1 t ht
  have hZ := (hRef.2.2.2 t ⟨ht.1,ht.2.trans ht01⟩).2.2
  have hCarrier : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
      (TransportedCanonicalReference.reference 1 (e ψ).vorticity t + (Scales.R L n : Plane))
      (3 * δ * Scales.R L n / 4) → tag p v e ψ (n,i) t x = 0 := by
    filter_upwards [hFixed] with x hx hout
    apply hx
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTriangle : ‖x - (TransportedCanonicalReference.reference 1 (e ψ).vorticity t +
        (Scales.R L n : Plane))‖ ≤
        ‖x - (Scales.R L n : Plane)‖ + ‖TransportedCanonicalReference.reference 1 (e ψ).vorticity t‖ := by
      simpa only [sub_add_eq_sub_sub,add_comm] using
        norm_sub_le (x - (Scales.R L n : Plane)) (TransportedCanonicalReference.reference 1 (e ψ).vorticity t)
    have hIn : ‖x - (Scales.R L n : Plane)‖ ≤ δ * Scales.R L n / 2 + U*t := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    change ‖TransportedCanonicalReference.reference 1 (e ψ).vorticity t‖ ≤ U*t at hZ
    exact hTriangle.trans ((add_le_add hIn hZ).trans (hLocal t ht).2)
  have hMem : MemLp (tag p v e ψ (n,i) t) 1 volume :=
    (((he ψ).2.2.2.2 (n,i)).2.2.2.1 t ⟨ht.1,ht.2.trans ht01⟩).1
  refine ⟨hCarrier,(SourceEssentialSupport.support_subset_closed hMem.aestronglyMeasurable
    Metric.isClosed_closedBall hCarrier).trans (Metric.closedBall_subset_ball ?_)⟩
  nlinarith only [hR]

end EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1
