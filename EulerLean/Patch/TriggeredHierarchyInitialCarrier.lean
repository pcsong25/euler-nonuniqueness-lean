import EulerLean.Patch.TriggeredHierarchyEulerParameterFamily
import EulerLean.Patch.QuietHierarchyInitialCarrier

/-!
# One actual initial macro prefix for every angle in a fixed compact interval

Source PDF28--30,67--69. The exact triggered Euler family is constructed
ONCE from its original fixed quiet datum and fixed outgoing central state.
All its factory, transport, current partition, probability, genuine first
moments and joint centroid continuity conclusions are retained.

The quiet source box controls ONLY lower configurations by size2. The top
uses the actual rotation-invariant norm of centralState(v). The honest
uniform static margin a_n+max(2,norm(centralState(v)))*d_n<=delta*R_n/2
therefore derives every actual initial half-radius macro carrier.
The separate prior-threshold module proves this margin before all cutoffs.

Actual continuous initial L1/Lq classes on ONE fixed compact angle interval
give ONE finite M before ANY prefix time is chosen. The shared pure formula
min(1,delta*R_N/[8*((kernelConjugateConstant(q)+1)*M+1)]) is positive and
works for ALL its angles/tags. Genuine current canonical norms, the active
transport carrier barrier and the ORIGINAL full unit-time canonical
reference produce closed3/4-radius carriers and essential OPEN macro balls.
No parameterwise time infimum, exceptional-label reference or supplied
current norm, speed, flow, initial carrier or good-prefix callback is used.

All original clocks, age0 disks, signs and selected maps remain literal.
The positive time may depend on N and the compact interval; it is not a
uniform-in-N continuation or a small source-speed estimate. No future
triggered stage, crossed section, relative forcing or shooting is claimed.
An empty angle interval is allowed, with the angle query then vacuous.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialCarrier
open Set Filter MeasureTheory Euler Vortex TriggeredHierarchyInitialData
open QuietHierarchyEulerParameterFamily (Indices Parameters radii strengths)
open TriggeredHierarchyEulerParameterFamily (TagData FactoryData PartitionData MomentData normalizedCenters tag)
open scoped Topology ENNReal

variable {q L B : ℝ} {N : ℕ} (p : Parameters q L B N) (v : VortexState)

theorem initial_norm_bound (hq : 3≤q) (ψlo ψhi : ℝ) :
    ∃ M≥0, ∀ ψ∈Icc ψlo ψhi,
      (eLpNorm (initial q L B p v ψ) 1 volume).toReal+
      (eLpNorm (initial q L B p v ψ) (ENNReal.ofReal q) volume).toReal≤M := by
  let : Fact (1≤(1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let : Fact (1≤ENNReal.ofReal q) :=
    ⟨one_le_ofReal_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ)<3) hq)⟩
  have hMem1 (ψ : ℝ) : MemLp (initial q L B p v ψ) 1 volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hMemQ (ψ : ℝ) : MemLp (initial q L B p v ψ) (ENNReal.ofReal q) volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have h1 : Continuous (fun ψ : ℝ => (hMem1 ψ).toLp (initial q L B p v ψ)) :=
    (TranslatedDiskLp.continuous_finiteDensity_class Finset.univ (radii q L) (strengths q L)
      le_rfl (by simp)).comp (continuous_centers p v)
  have hQ : Continuous (fun ψ : ℝ => (hMemQ ψ).toLp (initial q L B p v ψ)) :=
    (TranslatedDiskLp.continuous_finiteDensity_class Finset.univ (radii q L) (strengths q L)
      (one_le_ofReal_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ)<3) hq))
      ENNReal.ofReal_ne_top).comp (continuous_centers p v)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.norm.add hQ.norm).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun ψ hψ => ?_⟩
  have hh := (hC ψ hψ).trans (le_max_left C 0)
  simp only [Pi.add_apply] at hh
  rw [Lp.norm_toLp,Lp.norm_toLp] at hh
  rwa [Real.norm_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hh

theorem initial_carrier {δ : ℝ}
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n<1/16)
    (hMargin : ∀ n : ℕ, Scales.a q L n+max 2 ‖ConfigurationField.centralState v.1 v.2‖*
      Scales.d q L n≤δ*Scales.R L n/2)
    (ψ : ℝ) (n : Fin (N+1)) (i : Fin 4) (x : Plane)
    (hx : x∉Metric.closedBall (Scales.R L n : Plane) (δ*Scales.R L n/2)) :
    initialTag q L B p v ψ (n,i) x=0 := by
  let C := max 2 ‖ConfigurationField.centralState v.1 v.2‖
  have hCenter : ‖centers q L B p v ψ (n,i)-(Scales.R L n : Plane)‖≤C*Scales.d q L n := by
    by_cases hn : (n : ℕ)=N
    · simp [centers,hn,Real.norm_of_nonneg (Scales.d_pos q L N).le]
      exact (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm _ i).trans (le_max_right 2 ‖ConfigurationField.centralState v.1 v.2‖))
        (Scales.d_pos q L N).le).trans_eq (mul_comm _ _)
    · have hp : |p.val n|≤1/16 := (p.property n).trans (hb n).le
      have hSize := (CenteredGeometry.source_box_geometry 1 (p.val n) 0 0 0
        (by norm_num) hp (by norm_num) (by norm_num)).2.1 i
      simp only [centers,if_neg hn,QuietHierarchyEulerParameterFamily.centers,add_sub_cancel_left,
        norm_smul,Real.norm_of_nonneg (Scales.d_pos q L n).le]
      exact (mul_le_mul_of_nonneg_left (hSize.trans (le_max_left 2 _))
        (Scales.d_pos q L n).le).trans_eq (mul_comm _ _)
  have hout : x∉Metric.ball (centers q L B p v ψ (n,i)) (Scales.a q L n) := by
    intro hin
    apply hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTri := norm_sub_le_norm_sub_add_norm_sub x (centers q L B p v ψ (n,i)) (Scales.R L n : Plane)
    have hIn : ‖x-centers q L B p v ψ (n,i)‖<Scales.a q L n := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hin
    exact hTri.trans ((add_le_add hIn.le hCenter).trans (hMargin n))
  have hz := InitialClusterEnergy.translatedDensity_zero_of_notMem hout
  simpa only [initialTag,radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using hz

def PrefixData {hq₁ : 1<q}
    (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (initial q L B p v ψ)) (δ ψlo ψhi : ℝ) : Prop :=
  (∀ ψ (n : Fin (N+1)) i x, x∉Metric.closedBall (Scales.R L n : Plane) (δ*Scales.R L n/2) →
    initialTag q L B p v ψ (n,i) x=0) ∧
  ∃ M≥0,
    (∀ ψ∈Icc ψlo ψhi, (eLpNorm (initial q L B p v ψ) 1 volume).toReal+
      (eLpNorm (initial q L B p v ψ) (ENNReal.ofReal q) volume).toReal≤M) ∧
    0<QuietHierarchyInitialCarrier.prefixTime q L δ M N ∧
    QuietHierarchyInitialCarrier.prefixTime q L δ M N≤1 ∧
    ∀ ψ∈Icc ψlo ψhi, ∀ t∈Icc (0 : ℝ) (QuietHierarchyInitialCarrier.prefixTime q L δ M N),
      ∀ (n : Fin (N+1)) (i : Fin 4),
        (∀ᵐ x ∂(volume : Measure Plane), x∉Metric.closedBall
          (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(Scales.R L n : Plane))
          (3*δ*Scales.R L n/4) → tag p v e ψ (n,i) t x=0) ∧
        SourceEssentialSupport.essentialSupport (tag p v e ψ (n,i) t)⊆Metric.ball
          (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(Scales.R L n : Plane)) (δ*Scales.R L n)

theorem exists_family {δ : ℝ} (hq : 3≤q) (hL : 0≤L) (hδ : 0<δ)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n<1/16)
    (hMargin : ∀ n : ℕ, Scales.a q L n+max 2 ‖ConfigurationField.centralState v.1 v.2‖*
      Scales.d q L n≤δ*Scales.R L n/2) (ψlo ψhi : ℝ) :
    ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (by linarith : 1<q) (initial q L B p v ψ),
      (∀ ψ, Theorem12EvolutionConclusions (e ψ)) ∧ TagData (hq := by linarith) p v e ∧
      PartitionData (hq := by linarith) p v e ∧ FactoryData (hq := by linarith) p v e ∧
      MomentData (hq := by linarith) p v e ∧
      Continuous (fun z : ℝ×Icc (0 : ℝ) 1 => normalizedCenters (hq := by linarith) p v e z.1 z.2) ∧
      (∀ ψ (n : Fin (N+1)), (n : ℕ)<N → ∀ i : Fin 4,
        tag (hq := by linarith) p v e ψ (n,i) 0=TranslatedDiskLp.density (radii q L (n,i))
          (QuietHierarchyEulerParameterFamily.centers q L B p (n,i))) ∧
      PrefixData (hq₁ := by linarith) p v e δ ψlo ψhi := by
  obtain ⟨M,hM,hBound⟩ := initial_norm_bound p v hq ψlo ψhi
  obtain ⟨e,hE,he,hPart,hFactory,hMoment,hC,hTrace⟩ :=
    TriggeredHierarchyEulerParameterFamily.exists_family p v hq
  let U := (kernelConjugateConstant q+1)*M
  let t0 := QuietHierarchyInitialCarrier.prefixTime q L δ M N
  have hU : 0≤U := mul_nonneg (add_nonneg (kernelConjugateConstant_nonneg q) zero_le_one) hM
  have hDen : 0<8*(U+1) := by positivity
  have ht0 : 0<t0 := lt_min zero_lt_one (div_pos (mul_pos hδ (Scales.R_pos L N)) hDen)
  have ht01 : t0≤1 := min_le_left _ _
  have hTime : 8*(U+1)*t0≤δ*Scales.R L N := by
    have hh := (le_div_iff₀ hDen).mp (min_le_right 1 (δ*Scales.R L N/(8*(U+1))))
    exact (mul_comm _ _).le.trans hh
  have hSmall (n : Fin (N+1)) (t : ℝ) (ht : t∈Icc (0 : ℝ) t0) :
      2*(U*t)≤δ*Scales.R L n/4 := by
    have hRadius := mul_le_mul_of_nonneg_left
      (StoppedHierarchySeparation.radius_antitone hL (Nat.le_of_lt_succ n.isLt)) hδ.le
    have hUt := mul_le_mul_of_nonneg_left ht.2 hU
    nlinarith only [hTime,hRadius,hUt,ht0.le]
  refine ⟨e,hE,he,hPart,hFactory,hMoment,hC,hTrace,
    initial_carrier p v hb hMargin,M,hM,hBound,ht0,ht01,?_⟩
  intro ψ hψ t ht n i
  have hFlow := (he ψ).1
  have hTr := (he ψ).2.1
  have h1 : MemLp (initial q L B p v ψ) 1 volume := TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hTop : MemLp (initial q L B p v ψ) ⊤ volume := TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hQ : MemLp (initial q L B p v ψ) (ENNReal.ofReal q) volume := TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hSpeed (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) (x : Plane) : ‖canonicalVelocity ((e ψ).vorticity s) x‖≤U := by
    have hc1 := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow hTr h1 s hs
    have hcQ := Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow hTr hQ s hs
    apply norm_canonicalVelocity_le_of_norms_le (lt_of_lt_of_le (by norm_num : (2 : ℝ)<3) hq) hc1.1 hcQ.1
    simpa only [hc1.2,hcQ.2] using hBound ψ hψ
  have hRef := TransportedCanonicalReference.bounds zero_lt_one
    (lt_of_lt_of_le (by norm_num : (2 : ℝ)<3) hq) hFlow hTr h1 hTop (hBound ψ hψ)
  have hR : 0<δ*Scales.R L n := mul_pos hδ (Scales.R_pos L n)
  have hLocal (t : ℝ) (ht : t∈Icc (0 : ℝ) t0) :
      δ*Scales.R L n/2+U*t<δ*Scales.R L n ∧
      δ*Scales.R L n/2+U*t+U*t≤3*δ*Scales.R L n/4 := by
    have hh := hSmall n t ht
    constructor <;> nlinarith only [hR,hh]
  have hFixed := ShortTimeTransportCarrier.fixed_carrier
    (ρ := δ*Scales.R L n/2) (R := δ*Scales.R L n) (c := (Scales.R L n : Plane))
    hFlow ((he ψ).2.2.2.2 (n,i)).1 ⟨ht0.le,ht01⟩
    ⟨(half_pos hR).le,half_lt_self hR⟩ hU
    (Eventually.of_forall fun x hx => initial_carrier p v hb hMargin ψ n i x hx)
    (fun s hs x _ => hSpeed s ⟨hs.1,hs.2.trans ht01⟩ x)
    (hLocal t0 ⟨ht0.le,le_rfl⟩).1 t ht
  have hZ := (hRef.2.2.2 t ⟨ht.1,ht.2.trans ht01⟩).2.2
  have hCarrier : ∀ᵐ x ∂(volume : Measure Plane), x∉Metric.closedBall
      (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(Scales.R L n : Plane))
      (3*δ*Scales.R L n/4) → tag p v e ψ (n,i) t x=0 := by
    filter_upwards [hFixed] with x hx hout
    apply hx
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hTriangle : ‖x-(TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(Scales.R L n : Plane))‖≤
        ‖x-(Scales.R L n : Plane)‖+‖TransportedCanonicalReference.reference 1 (e ψ).vorticity t‖ := by
      simpa only [sub_add_eq_sub_sub,add_comm] using
        norm_sub_le (x-(Scales.R L n : Plane)) (TransportedCanonicalReference.reference 1 (e ψ).vorticity t)
    have hIn : ‖x-(Scales.R L n : Plane)‖≤δ*Scales.R L n/2+U*t := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
    change ‖TransportedCanonicalReference.reference 1 (e ψ).vorticity t‖≤U*t at hZ
    exact hTriangle.trans ((add_le_add hIn hZ).trans (hLocal t ht).2)
  have hMem : MemLp (tag p v e ψ (n,i) t) 1 volume :=
    (((he ψ).2.2.2.2 (n,i)).2.2.2.1 t ⟨ht.1,ht.2.trans ht01⟩).1
  refine ⟨hCarrier,(SourceEssentialSupport.support_subset_closed hMem.aestronglyMeasurable
    Metric.isClosed_closedBall hCarrier).trans (Metric.closedBall_subset_ball ?_)⟩
  nlinarith only [hR]

end EulerLean.Patch.TriggeredHierarchyInitialCarrier
