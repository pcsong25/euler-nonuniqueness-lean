import EulerLean.Patch.QuietHierarchyEulerParameterFamily
import EulerLean.Patch.InitialHierarchyCarrier

/-!
# One genuine initial macro-carrier prefix for the quiet Euler family

Source PDF pp.28--30 and68--69: initialize the common moving macro balls
for the SAME actual finite quiet family. The honest static margins
`a_n+2*d_n <= delta*R_n/2` and initial unstable widths hold BEFORE N.
The actual inverse-chart size2 bound puts each original disk in its
half-radius macro ball; no initial carrier or center identity is assumed.

Actual continuous initial L1/Lq quotient classes on the compact parameter
box derive ONE finite bound M before ANY carrier-time choice. Define ONE
physical time min(1,delta*R_N/[8*((kernelConjugateConstant(q)+1)*M+1)]).
Original canonical transport conserves these norms, giving a common
finite speed bound for every parameter. The existing active-trajectory
carrier theorem and actual all-label canonical reference bounds apply at
this explicit SAME time, with no parameterwise time infimum.

The genuine family constructor is called ONCE. Its selected regularized
factories, pressure, total/tag representatives, maps, current partition,
normalization, continuity and initial trace are all retained. Tags are
explicitly zero beyond N. The resulting AE closed3/4-radius carriers
place the actual density-measure essential supports in the OPEN macro
balls, throughout the common closed initial physical interval.

The time may depend on N and M; this is neither a unit-time nor a
uniform-in-N result, and finite global speed is not a small source speed.
No source clock/age/phase reset, other-stop improvement or quiet selection
is asserted. Frozen sources and the private library remain unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.QuietHierarchyInitialCarrier
open Set Filter MeasureTheory Euler Vortex QuietHierarchyEulerParameterFamily
open scoped Topology ENNReal

/-- The source disks are padded by the literal zero density beyond the cutoff. -/
def initialTag (q L B : ℝ) {N : ℕ} (p : Parameters q L B N) (n : ℕ) (i : Fin 4) : Plane → ℝ :=
  if hn : n ≤ N then TranslatedDiskLp.density (Scales.a q L n)
    (centers q L B p (⟨n,Nat.lt_succ_of_le hn⟩,i)) else 0

/-- No new map is selected for any tag, including those outside the cutoff. -/
def tag {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p))
    (p : Parameters q L B N) (n : ℕ) (i : Fin 4) : ℝ → Plane → ℝ :=
  if hn : n ≤ N then FiniteDiskEulerContinuity.tag (e p) (Scales.a q L n)
    (centers q L B p (⟨n,Nat.lt_succ_of_le hn⟩,i)) else 0

/-- This is a physical time, common to ALL parameters; it is not a source clock reset. -/
def prefixTime (q L δ M : ℝ) (N : ℕ) : ℝ :=
  min 1 (δ*Scales.R L N/(8*((kernelConjugateConstant q+1)*M+1)))

/-- Genuine compactness of the actual initial Lp classes precedes the common time choice. -/
theorem initial_norm_bound {q L B : ℝ} (hq : 3 ≤ q)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Parameters q L B N,
      (eLpNorm (initial q L B p) 1 volume).toReal+
        (eLpNorm (initial q L B p) (ENNReal.ofReal q) volume).toReal ≤ M := by
  let : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq)⟩
  have hC := continuous_centers hb (N := N)
  have hMem1 (p : Parameters q L B N) : MemLp (initial q L B p) 1 volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hMemQ (p : Parameters q L B N) : MemLp (initial q L B p) (ENNReal.ofReal q) volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have h1 : Continuous (fun p : Parameters q L B N =>
      (hMem1 p).toLp (initial q L B p)) :=
    (TranslatedDiskLp.continuous_finiteDensity_class Finset.univ (radii q L) (strengths q L)
      le_rfl (by simp)).comp hC
  have hQ : Continuous (fun p : Parameters q L B N =>
      (hMemQ p).toLp (initial q L B p)) :=
    (TranslatedDiskLp.continuous_finiteDensity_class Finset.univ (radii q L) (strengths q L)
      (one_le_ofReal_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq)) ENNReal.ofReal_ne_top).comp hC
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set (Parameters q L B N))).exists_bound_of_continuousOn
    (h1.norm.add hQ.norm).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun p => ?_⟩
  have hh := (hC p (mem_univ _)).trans (le_max_left C 0)
  simp only [Pi.add_apply] at hh
  rw [Lp.norm_toLp,Lp.norm_toLp] at hh
  rwa [Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hh

private theorem initial_carrier {q L B δ : ℝ} {N : ℕ}
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16)
    (hMargin : ∀ n : ℕ, Scales.a q L n+2*Scales.d q L n ≤ δ*Scales.R L n/2)
    (p : Parameters q L B N) (n : ℕ) (hn : n ≤ N) (i : Fin 4) (x : Plane)
    (hx : x ∉ Metric.closedBall (Scales.R L n : Plane) (δ*Scales.R L n/2)) :
    initialTag q L B p n i x = 0 := by
  have hp : |p.val ⟨n,Nat.lt_succ_of_le hn⟩| ≤ 1/16 :=
    (p.property ⟨n,Nat.lt_succ_of_le hn⟩).trans (hb n).le
  have hSize := (CenteredGeometry.source_box_geometry 1 (p.val ⟨n,Nat.lt_succ_of_le hn⟩) 0 0 0
    (by norm_num) hp (by norm_num) (by norm_num)).2.1 i
  have hCenter : ‖centers q L B p (⟨n,Nat.lt_succ_of_le hn⟩,i)-(Scales.R L n : Plane)‖ ≤ 2*Scales.d q L n := by
    simp only [centers,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Scales.d_pos q L n).le]
    exact (mul_le_mul_of_nonneg_left hSize (Scales.d_pos q L n).le).trans_eq (mul_comm _ _)
  have hout : x ∉ Metric.ball (centers q L B p (⟨n,Nat.lt_succ_of_le hn⟩,i)) (Scales.a q L n) := by
    intro hin
    apply hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTriangle := norm_sub_le_norm_sub_add_norm_sub x
      (centers q L B p (⟨n,Nat.lt_succ_of_le hn⟩,i)) (Scales.R L n : Plane)
    have hIn : ‖x-centers q L B p (⟨n,Nat.lt_succ_of_le hn⟩,i)‖ < Scales.a q L n := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hin
    exact hTriangle.trans ((add_le_add hIn.le hCenter).trans (hMargin n))
  have hz := InitialClusterEnergy.translatedDensity_zero_of_notMem hout
  simp only [initialTag,dif_pos hn]
  simpa only [TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using hz

private theorem padded_transport {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    {e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)}
    (he : TagData e) (p : Parameters q L B N) (n : ℕ) (i : Fin 4) :
    Flow.ExactTransportOn 1 (tag e p n i) (initialTag q L B p n i) (e p).flow := by
  by_cases hn : n ≤ N
  · simpa only [tag,initialTag,dif_pos hn,radii] using
      ((he p).2.2.2.2 (⟨n,Nat.lt_succ_of_le hn⟩,i)).1
  · intro t ht
    exact Eventually.of_forall fun x => by simp only [tag,initialTag,dif_neg hn,Pi.zero_apply]

-- OUTPUT-only property: the common time is an explicit function of ONE uniform norm bound.
def PrefixData {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)) (δ : ℝ) : Prop :=
  (∀ p n i, Flow.ExactTransportOn 1 (tag e p n i) (initialTag q L B p n i) (e p).flow) ∧
  (∀ (p : Parameters q L B N) n, n ≤ N → ∀ i x, x ∉ Metric.closedBall (Scales.R L n : Plane) (δ*Scales.R L n/2) →
    initialTag q L B p n i x = 0) ∧
  ∃ M : ℝ, 0 ≤ M ∧
    (∀ p : Parameters q L B N, (eLpNorm (initial q L B p) 1 volume).toReal+
      (eLpNorm (initial q L B p) (ENNReal.ofReal q) volume).toReal ≤ M) ∧
    0 < prefixTime q L δ M N ∧ prefixTime q L δ M N ≤ 1 ∧
    ∀ p t, t ∈ Icc (0 : ℝ) (prefixTime q L δ M N) → ∀ n ≤ N, ∀ i,
      (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
        (TransportedCanonicalReference.reference 1 (e p).vorticity t+(Scales.R L n : Plane))
        (3*δ*Scales.R L n/4) → tag e p n i t x = 0) ∧
      SourceEssentialSupport.essentialSupport (tag e p n i t) ⊆ Metric.ball
        (TransportedCanonicalReference.reference 1 (e p).vorticity t+(Scales.R L n : Plane)) (δ*Scales.R L n)

private theorem displacement_arithmetic {r U t0 t : ℝ}
    (hU : 0 ≤ U) (ht0 : 0 ≤ t0) (ht : t ≤ t0)
    (hTime : 8*(U+1)*t0 ≤ r) : 2*(U*t) ≤ r/4 := by
  have hUt := mul_le_mul_of_nonneg_left ht hU
  nlinarith only [hTime,hUt,ht0]

private theorem quarter_arithmetic {r v : ℝ} (hr : 0 < r) (hv : 2*v ≤ r/4) :
    r/2+v < r ∧ r/2+v+v ≤ 3*r/4 ∧ 3*r/4 < r := by
  constructor
  · linarith only [hr,hv]
  constructor
  · linarith only [hv]
  · linarith only [hr]

private theorem common_prefix {q L B δ M : ℝ} {N : ℕ} {hq₁ : 1 < q}
    (hq : 3 ≤ q) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16)
    (hMargin : ∀ n : ℕ, Scales.a q L n+2*Scales.d q L n ≤ δ*Scales.R L n/2)
    {e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₁ (initial q L B p)}
    (he : TagData e) (hM : 0 ≤ M)
    (hBound : ∀ p : Parameters q L B N, (eLpNorm (initial q L B p) 1 volume).toReal+
      (eLpNorm (initial q L B p) (ENNReal.ofReal q) volume).toReal ≤ M) : PrefixData e δ := by
  let U := (kernelConjugateConstant q+1)*M
  let t0 := prefixTime q L δ M N
  have hU : 0 ≤ U := mul_nonneg (add_nonneg (kernelConjugateConstant_nonneg q) zero_le_one) hM
  have hDen : 0 < 8*(U+1) := by positivity
  have ht0 : 0 < t0 := lt_min zero_lt_one (div_pos (mul_pos hδ (Scales.R_pos L N)) hDen)
  have ht01 : t0 ≤ 1 := min_le_left _ _
  have hTime : 8*(U+1)*t0 ≤ δ*Scales.R L N := by
    have hh := (le_div_iff₀ hDen).mp (min_le_right 1 (δ*Scales.R L N/(8*(U+1))))
    change 8*(U+1)*min 1 (δ*Scales.R L N/(8*(U+1))) ≤ δ*Scales.R L N
    exact (mul_comm _ _).le.trans hh
  have hSmall (n : ℕ) (hn : n ≤ N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t0) :
      2*(U*t) ≤ δ*Scales.R L n/4 := by
    have hRadius := mul_le_mul_of_nonneg_left (StoppedHierarchySeparation.radius_antitone hL hn) hδ.le
    exact displacement_arithmetic hU ht0.le ht.2 (hTime.trans hRadius)
  refine ⟨padded_transport he,fun p n hn i x hx => initial_carrier hb hMargin p n hn i x hx,
    M,hM,hBound,ht0,ht01,?_⟩
  intro p t ht n hn i
  have hFlow := (he p).1
  have hTr := (he p).2.1
  have h1 : MemLp (initial q L B p) 1 volume := TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hTop : MemLp (initial q L B p) ⊤ volume := TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hQ : MemLp (initial q L B p) (ENNReal.ofReal q) volume := TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hSpeed (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Plane) :
      ‖canonicalVelocity ((e p).vorticity s) x‖ ≤ U := by
    have hc1 := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow hTr h1 s hs
    have hcQ := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow hTr hQ s hs
    apply norm_canonicalVelocity_le_of_norms_le (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hq) hc1.1 hcQ.1
    simpa only [hc1.2,hcQ.2] using hBound p
  have hRef := TransportedCanonicalReference.bounds zero_lt_one (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hq)
    hFlow hTr h1 hTop (hBound p)
  have hR : 0 < δ*Scales.R L n := mul_pos hδ (Scales.R_pos L n)
  have hFixed := ShortTimeTransportCarrier.fixed_carrier
    (ρ := δ*Scales.R L n/2) (R := δ*Scales.R L n) (c := (Scales.R L n : Plane))
    hFlow (padded_transport he p n i) ⟨ht0.le,ht01⟩
    ⟨(half_pos hR).le,half_lt_self hR⟩ hU
    (Eventually.of_forall fun x hx => initial_carrier hb hMargin p n hn i x hx)
    (fun s hs x _ => hSpeed s ⟨hs.1,hs.2.trans ht01⟩ x)
    (quarter_arithmetic hR (hSmall n hn t0 ⟨ht0.le,le_rfl⟩)).1 t ht
  have hZ := (hRef.2.2.2 t ⟨ht.1,ht.2.trans ht01⟩).2.2
  have hCarrier : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall
      (TransportedCanonicalReference.reference 1 (e p).vorticity t+(Scales.R L n : Plane))
      (3*δ*Scales.R L n/4) → tag e p n i t x = 0 := by
    filter_upwards [hFixed] with x hx hout
    apply hx
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTriangle : ‖x-(TransportedCanonicalReference.reference 1 (e p).vorticity t+(Scales.R L n : Plane))‖ ≤
        ‖x-(Scales.R L n : Plane)‖+‖TransportedCanonicalReference.reference 1 (e p).vorticity t‖ := by
      simpa only [sub_add_eq_sub_sub,add_comm] using
        norm_sub_le (x-(Scales.R L n : Plane)) (TransportedCanonicalReference.reference 1 (e p).vorticity t)
    have hIn : ‖x-(Scales.R L n : Plane)‖ ≤ δ*Scales.R L n/2+U*t := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    have hh := hSmall n hn t ht
    change ‖TransportedCanonicalReference.reference 1 (e p).vorticity t‖ ≤ U*t at hZ
    exact hTriangle.trans ((add_le_add hIn hZ).trans (by
      simpa only [mul_assoc] using (quarter_arithmetic hR hh).2.1))
  have hMem : MemLp (tag e p n i t) 1 volume := by
    simpa only [tag,dif_pos hn,radii] using
      (((he p).2.2.2.2 (⟨n,Nat.lt_succ_of_le hn⟩,i)).2.2.2.1 t ⟨ht.1,ht.2.trans ht01⟩).1
  exact ⟨hCarrier,(SourceEssentialSupport.support_subset_closed hMem.aestronglyMeasurable
    Metric.isClosed_closedBall hCarrier).trans (Metric.closedBall_subset_ball (by
      simpa only [mul_assoc] using (quarter_arithmetic hR (hSmall n hn t ht)).2.2))⟩

/-- Genuine common initialization on the SAME constructed Euler family, retaining every
factory/tag/continuity/trace output. This time may depend on N. -/
theorem exists_family {q L B δ : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16)
    (hMargin : ∀ n : ℕ, Scales.a q L n+2*Scales.d q L n ≤ δ*Scales.R L n/2) (N : ℕ) :
    ∃ e : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq) (initial q L B p),
      (∀ p, Theorem12EvolutionConclusions (e p)) ∧ TagData e ∧ PartitionData e ∧ FactoryData e ∧ MomentData e ∧
      Continuous (fun z : Parameters q L B N × Icc (0 : ℝ) 1 =>
        normalizedCenters (q := q) (L := L) (B := B) (N := N) (hq := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq) e z.1 z.2) ∧
      Continuous (fun z : Parameters q L B N × Icc (0 : ℝ) 1 =>
        unstable (q := q) (L := L) (B := B) (N := N) (hq := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq) e z.1 z.2) ∧
      (∀ p : Parameters q L B N, unstable (q := q) (L := L) (B := B) (N := N) (hq := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hq) e p 0 = p.val) ∧
      PrefixData e δ := by
  obtain ⟨M,hM,hBound⟩ := initial_norm_bound hq hb N
  obtain ⟨e,hE,hTag,hPart,hFactory,hMoment,hC,hU,hTrace⟩ := QuietHierarchyEulerParameterFamily.exists_family hq hb N
  exact ⟨e,hE,hTag,hPart,hFactory,hMoment,hC,hU,hTrace,common_prefix hq hL hδ hb hMargin hTag hM hBound⟩

end EulerLean.Patch.QuietHierarchyInitialCarrier
