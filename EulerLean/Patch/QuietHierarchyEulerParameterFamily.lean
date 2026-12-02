import EulerLean.Euler.BoundedEulerEvolution
import EulerLean.Euler.ConstructedCanonicalTagData
import EulerLean.Euler.FiniteDiskParameterContinuity
import EulerLean.Patch.InitialClusterEnergy
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Scales.ReferenceBoxSmall
import EulerLean.Foundation.OutwardBoxFirstExit
import EulerLean.Vortex.ConfigurationField
import EulerLean.Vortex.CenteredChart
import EulerLean.Vortex.ContinuousUnstableObservable

/-!
# An actual finite Euler family over the quiet unstable box

Source PDF pp.68--69, the genuine finite-family input to Proposition6.7.
For ONE already fixed q,L,B and the uniform all-index width margin,
EVERY finite cutoff receives the literal source disks: radii a_n,
strengths Gamma_n*(+,+,-,-), centers R_n+d_n*configuration(1,U_n,0,0,0).
ALL initial phases are zero. A common initial compact carrier is derived
before the actual regularized total factories and pressures are chosen.
The proved bounded Euler construction supplies genuine unforced evolutions
and every individual Theorem1.2 conclusion, rather than incoming Euler data.

Only these SAME selected inverses define the unsigned tags. Their actual
transport, joint measurability, pointwise initial trace, conserved norms,
finite carriers, probability and genuine first moments are proved outputs.
The CURRENT signed partition is pointwise. Factory witnesses are retained
as outputs for later history constructions, never assumed as certificates.

Actual finite-disk parameter continuity gives joint centroid C0 on the
whole closed physical unit interval. Genuine weighted rows precede the
normalized-density center identity. The denominator-clamped auxiliary U
is globally jointly C0 and has exact initial trace U(p,0)=p; half-axis
cancellation and the original inverse chart prove that trace.

This constructs no quiet selection, exit, positive Delta-U crossing or
other-stop improvement. A safe auxiliary-U prefix alone does not supply
macro carriers, chart membership, variance or source budgets. Source clocks
remain t=tau_n*s; the common family time is physical time, with no age or
phase reset. Positive B gives a genuine nonempty compact box separately.
No private module is imported or edited; default proof limits are used.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.QuietHierarchyEulerParameterFamily
open Set Filter MeasureTheory Euler Vortex
open scoped Topology ENNReal

abbrev Indices (N : ℕ) := Fin (N+1) × Fin 4
abbrev Parameters (q L B : ℝ) (N : ℕ) :=
  ↥(OutwardBoxFirstExit.box (fun n : Fin (N+1) => B*Scales.ReferenceBox.width q L n))

def radii (q L : ℝ) {N : ℕ} (j : Indices N) : ℝ := Scales.a q L j.1

def strengths (q L : ℝ) {N : ℕ} (j : Indices N) : ℝ :=
  Scales.Gamma q L j.1 * ConfigurationField.strength j.2

def centers (q L B : ℝ) {N : ℕ} (p : Parameters q L B N) (j : Indices N) : Plane :=
  (Scales.R L j.1 : Plane) + Scales.d q L j.1 •
    CenteredGeometry.configuration 1 (p.val j.1) 0 0 0 j.2

def initial (q L B : ℝ) {N : ℕ} (p : Parameters q L B N) : Plane → ℝ :=
  TranslatedDiskLp.finiteDensity Finset.univ (radii q L) (strengths q L) (centers q L B p)

private theorem compact_box {I : Type*} [Fintype I] (b : I → ℝ) :
    IsCompact (OutwardBoxFirstExit.box b) := by
  have he : OutwardBoxFirstExit.box b = Set.pi univ (fun i => Icc (-b i) (b i)) := by
    ext p
    simp only [OutwardBoxFirstExit.box, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

instance parameterCompact (q L B : ℝ) (N : ℕ) : CompactSpace (Parameters q L B N) :=
  isCompact_iff_compactSpace.mp (compact_box _)


/-- A positive source width gives a genuine, nonempty compact parameter box. -/
theorem parameters_nonempty {q L B : ℝ} (hB : 0 < B) (N : ℕ) :
    Nonempty (Parameters q L B N) := by
  refine ⟨⟨0,fun n => ?_⟩⟩
  have hw : 0 < Scales.ReferenceBox.width q L n :=
    add_pos_of_pos_of_nonneg
      (mul_pos (Scales.tau_pos q L n) (Real.rpow_pos_of_pos (Scales.h_pos L) _)) (sq_nonneg _)
  simpa only [Pi.zero_apply,abs_zero] using (mul_pos hB hw).le

private theorem small_parameters {q L B : ℝ} {N : ℕ}
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16)
    (p : Parameters q L B N) (n : Fin (N+1)) : (1, p.val n, (0 : ℝ)) ∈ smallSaddleBox := by
  have hp : |p.val n| ≤ 1/16 := (p.property n).trans (hb n).le
  refine ⟨by norm_num, ?_, by norm_num⟩
  constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2]

/-- Actual smooth inverse-chart insertion, with all phases and offsets fixed at zero. -/
theorem continuous_centers {q L B : ℝ} {N : ℕ}
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) :
    Continuous (centers q L B (N := N)) := by
  apply continuous_pi
  intro j
  have hc : Continuous (fun p : Parameters q L B N =>
      ((1, p.val j.1, (0 : ℝ)), ((0 : ℝ), (0 : Plane))) :
      Parameters q L B N → FullChartSmooth.Parameters) := by
    have hu : Continuous (fun p : Parameters q L B N => p.val j.1) :=
      (continuous_apply j.1).comp continuous_subtype_val
    exact (continuous_const.prodMk (hu.prodMk continuous_const)).prodMk continuous_const
  have hI : Continuous (fun p : Parameters q L B N =>
      FullChartSmooth.inverseConfiguration ((1,p.val j.1,0),(0,0))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (FullChartSmooth.contDiffAt_inverseConfiguration _
      ⟨smallSaddleBox_subset_inverseSaddleDomain (small_parameters hb p j.1), mem_univ _⟩).continuousAt.comp hc.continuousAt
  exact continuous_const.add (((continuous_apply j.2).comp hI).const_smul (Scales.d q L j.1))

-- This is OUTPUT data, discharged below by the actual constructed factories.
def TagData {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)) : Prop :=
  ∀ p,
    Flow.IsInvertibleRegularLagrangianFlowOn 1
      (fun t => canonicalVelocity ((e p).vorticity t)) (e p).flow (e p).inverseFlow ∧
    Flow.ExactTransportOn 1 (e p).vorticity (initial q L B p) (e p).flow ∧
    (e p).vorticity 0 = initial q L B p ∧
    AEStronglyMeasurable (Function.uncurry (e p).vorticity)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
    ∀ j : Indices N,
      let μ := FiniteDiskEulerContinuity.tag (e p) (radii q L j) (centers q L B p j)
      Flow.ExactTransportOn 1 μ (TranslatedDiskLp.density (radii q L j) (centers q L B p j)) (e p).flow ∧
      μ 0 = TranslatedDiskLp.density (radii q L j) (centers q L B p j) ∧
      AEStronglyMeasurable (Function.uncurry μ)
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (μ t) 1 volume ∧
        eLpNorm (μ t) 1 volume = eLpNorm (TranslatedDiskLp.density (radii q L j) (centers q L B p j)) 1 volume ∧
        MemLp (μ t) ⊤ volume ∧
        eLpNorm (μ t) ⊤ volume = eLpNorm (TranslatedDiskLp.density (radii q L j) (centers q L B p j)) ⊤ volume) ∧
      ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (0 : Plane) R → μ t x = 0

private theorem common_initial_support {q L B : ℝ} {N : ℕ}
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : Parameters q L B N, ∀ x : Plane,
      x ∉ Metric.closedBall (0 : Plane) R → initial q L B p x = 0 := by
  classical
  obtain ⟨C,hC⟩ := (isCompact_univ : IsCompact (univ : Set (Parameters q L B N))).exists_bound_of_continuousOn
    (continuous_centers hb).continuousOn
  let R := max C 0 + (∑ j : Indices N, |radii q L j|) + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  refine ⟨R,hR,fun p x hx => ?_⟩
  apply Finset.sum_eq_zero
  intro j _
  have hc : ‖centers q L B p j‖ ≤ max C 0 :=
    (norm_le_pi_norm _ j).trans ((hC p (mem_univ _)).trans (le_max_left C 0))
  have ha : radii q L j ≤ ∑ k : Indices N, |radii q L k| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (radii q L k)) (Finset.mem_univ j))
  have hout : x ∉ Metric.ball (centers q L B p j) (radii q L j) := by
    intro hin
    have ht := norm_add_le (x-centers q L B p j) (centers q L B p j)
    rw [sub_add_cancel] at ht
    have hxin : ‖x‖ ≤ R := by
      have hi : ‖x-centers q L B p j‖ < radii q L j := by simpa only [Metric.mem_ball,dist_eq_norm] using hin
      dsimp [R]
      linarith
    exact hx (by simpa only [Metric.mem_closedBall,dist_zero_right] using hxin)
  have hz := InitialClusterEnergy.translatedDensity_zero_of_notMem hout
  simpa only [initial, TranslatedDiskLp.finiteDensity, TranslatedDiskLp.density,
    InitialClusterEnergy.translatedDensity, sub_eq_add_neg, hz, mul_zero] using congrArg (fun a : ℝ => strengths q L j * a) hz

/-- The CURRENT signed finite partition is literal, with the SAME inverse in every tag. -/
def PartitionData {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)) : Prop :=
  ∀ p t x, (e p).vorticity t x = ∑ j : Indices N, strengths q L j *
    FiniteDiskEulerContinuity.tag (e p) (radii q L j) (centers q L B p j) t x

/-- Output witness for the original total factories and genuine constructed pressure.
All choices precede the individual unsigned tags. -/
def FactoryData {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)) : Prop :=
  let h1 : ∀ p : Parameters q L B N, MemLp (initial q L B p) 1 volume :=
    fun _ => TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  let hTop : ∀ p : Parameters q L B N, MemLp (initial q L B p) ⊤ volume :=
    fun _ => TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  ∃ R : ℝ, 0 < R ∧ ∃ hs : ∀ p : Parameters q L B N, ∀ x : Plane,
      x ∉ Metric.closedBall (0 : Plane) R → initial q L B p x = 0,
    ∃ X : Parameters q L B N → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane),
    ∃ hX : ∀ p k, RegularizedEuler.Conclusion (initial q L B p) (h1 p) k R (X p k),
    ∃ P : Parameters q L B N → ℝ → Plane → ℝ,
    ∃ hP : ∀ p, BoundedEulerTimeAverages.JointPoissonPressure
      (BoundedEulerFlow.field (initial q L B p) R (X p)) (P p),
    ∀ p, e p = BoundedEulerEvolution.evolution q hq (h1 p) (hTop p) (hs p) (hX p) (hP p)

private theorem exists_models {q L B : ℝ} {N : ℕ} (hq : 1 < q)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) :
    ∃ e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p),
      (∀ p, Theorem12EvolutionConclusions (e p)) ∧ TagData e ∧ PartitionData e ∧ FactoryData e := by
  classical
  have h1 (p : Parameters q L B N) : MemLp (initial q L B p) 1 volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hTop (p : Parameters q L B N) : MemLp (initial q L B p) ⊤ volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  obtain ⟨R,hR,hs⟩ := common_initial_support hb (N := N)
  choose X hX using fun p k => RegularizedEuler.exists_on_label_ball (h1 p) (hTop p) (hs p) k
  choose P hP using fun p => JointPressure.exists_joint_pressure_constructed (h1 p) (hTop p) (hs p) (hX p)
  let e (p : Parameters q L B N) := BoundedEulerEvolution.evolution q hq (h1 p) (hTop p) (hs p) (hX p) (hP p)
  refine ⟨e,fun p => BoundedEulerEvolution.theorem12Conclusions q hq (h1 p) (hTop p) (hs p) (hX p) (hP p),?_,?_,?_⟩
  · intro p
    have hdata (j : Indices N) := ConstructedCanonicalTagData.properties
      (h1 p) (hTop p) (hs p) (hX p)
      (TranslatedDiskLp.memLp (radii q L j) (centers q L B p j) 1)
      (TranslatedDiskLp.memLp (radii q L j) (centers q L B p j) ⊤)
      (by
        have heq : TranslatedDiskLp.density (radii q L j) (centers q L B p j) =
            InitialClusterEnergy.translatedDensity (radii q L j) (centers q L B p j) := by
          funext x
          simp only [TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
        rw [heq]
        exact InitialClusterEnergy.hasCompactSupport_translatedDensity (Scales.a_pos q L j.1) _)
    have hd := hdata (0,0)
    refine ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,fun j => ?_⟩
    have hh := hdata j
    obtain ⟨Rt,hRt,hsRt,_⟩ := hh.2.2.2.2.2.2.2.2
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.1,
      Rt,hRt,hsRt⟩
  · intro p t x
    rfl
  · exact ⟨R,hR,hs,X,hX,P,hP,fun _ => rfl⟩

def normalizedCenters {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p))
    (p : Parameters q L B N) (t : ℝ) (n : Fin (N+1)) (i : Fin 4) : Plane :=
  (Scales.d q L n)⁻¹ • ∫ x : Plane,
    FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) t x • x

def unstable {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p))
    (p : Parameters q L B N) (t : ℝ) (n : Fin (N+1)) : ℝ :=
  ContinuousUnstableObservable.value ((CenteredChart.axesCLM (normalizedCenters e p t n)).1)


-- All these statements are OUTPUTS about the same literal inverse-composed tags.
def MomentData {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)) : Prop :=
  ∀ p (n : Fin (N+1)) (i : Fin 4) t, t ∈ Icc (0 : ℝ) 1 →
    let μ := FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i))
    (∀ x, 0 ≤ μ t x) ∧ (∫ x : Plane, μ t x) = 1 ∧
      Integrable (fun x : Plane => μ t x • x) volume ∧
      Integrable (fun y : Plane => CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ t) y • y) volume ∧
      CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ t)) =
        normalizedCenters e p t n i

private theorem moment_data {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    {e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)}
    (he : TagData e) : MomentData e := by
  intro p n i t ht
  let μ := FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i))
  have hTag := (he p).2.2.2.2 (n,i)
  have hTop : MemLp (μ t) ⊤ volume := (hTag.2.2.2.1 t ht).2.2.1
  obtain ⟨R,_,hs⟩ := hTag.2.2.2.2
  have hm := SourceProbabilityMoments.centroid (Scales.d_pos q L n) hTop (hs t ht)
  have hmass0 : (∫ x : Plane, TranslatedDiskLp.density (radii q L (n,i)) (centers q L B p (n,i)) x) = 1 := by
    simpa only [radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using
      InitialClusterEnergy.integral_translatedDensity (Scales.a_pos q L n) (centers q L B p (n,i))
  have hmass : (∫ x : Plane, μ t x) = 1 := by
    exact (integral_comp_measurePreserving ((he p).1.inverse_at t ht).inverse_measurePreserving
      (TranslatedDiskLp.memLp (radii q L (n,i)) (centers q L B p (n,i)) 1).aestronglyMeasurable).trans hmass0
  exact ⟨fun x => DiskDensity.density_nonneg _ _,hmass,hm.1,hm.2.1,hm.2.2⟩

private theorem continuous_normalizedCenters {q L B : ℝ} {N : ℕ} {hq₁ : 1 < q} (hq : 3 ≤ q)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16)
    (e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₁ (initial q L B p)) :
    Continuous (fun z : Parameters q L B N × Icc (0 : ℝ) 1 => normalizedCenters e z.1 z.2) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro i
  have h := FiniteDiskParameterContinuity.continuous_moments (radii q L) (strengths q L)
    (fun j => Scales.a_pos q L j.1) hq (centers q L B) (continuous_centers hb) e (n,i) continuous_id
  have hu := ContinuousMap.continuous_uncurry_of_continuous
    (⟨_,h⟩ : C(Parameters q L B N,C(Icc (0 : ℝ) 1,Plane)))
  exact hu.const_smul ((Scales.d q L n)⁻¹ : ℝ)

private theorem unstable_initial {q L B : ℝ} {N : ℕ} {hq : 1 < q}
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16)
    {e : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq (initial q L B p)}
    (he : TagData e) (p : Parameters q L B N) (n : Fin (N+1)) : unstable e p 0 n = p.val n := by
  have hcent (i : Fin 4) : normalizedCenters e p 0 n i =
      (Scales.d q L n)⁻¹ • (Scales.R L n : Plane) + CenteredGeometry.configuration 1 (p.val n) 0 0 0 i := by
    have ht := ((he p).2.2.2.2 (n,i)).2.1
    have hI := InitialClusterEnergy.integrable_weighted_translated (radii q L (n,i)) (centers q L B p (n,i)) continuous_id
    have hc := InitialClusterEnergy.center_translatedDensity (Scales.a_pos q L n) (centers q L B p (n,i))
    have hh : (∫ x : Plane, FiniteDiskEulerContinuity.tag (e p) (radii q L (n,i)) (centers q L B p (n,i)) 0 x • x) = centers q L B p (n,i) := by
      rw [ht]
      simpa only [radii,CorrectedEnergyStatic.center,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using hc
    rw [normalizedCenters,hh,centers,smul_add,smul_smul,inv_mul_cancel₀ (Scales.d_pos q L n).ne',one_smul]
  have haxes : (CenteredChart.axesCLM (normalizedCenters e p 0 n)).1 = Reconstruction.fromSaddle 1 (p.val n) 0 0 := by
    apply Prod.ext
    · change (normalizedCenters e p 0 n 0-normalizedCenters e p 0 n 1)/2 = _
      rw [hcent,hcent,add_sub_add_left_eq_sub]
      exact CenteredGeometry.points_positive_half_separation _ _ _
    · change (normalizedCenters e p 0 n 2-normalizedCenters e p 0 n 3)/2 = _
      rw [hcent,hcent,add_sub_add_left_eq_sub]
      exact CenteredGeometry.points_negative_half_separation _ _ _
  rw [unstable,haxes,ContinuousUnstableObservable.eq_actualU]
  · have hh := congrArg (fun z : FullChartSmooth.Parameters => z.1.2.1)
      (ForwardChart.forward_inverseTuple 0 ((1,p.val n,0),(0,0)) (small_parameters hb p n)
        (by simpa using (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ)≤8))))
    exact hh
  · have hh := ContinuousUnstableObservable.source_box_margin 1 (p.val n) 0 0
      (by norm_num) ((p.property n).trans (hb n).le) (by norm_num)
    dsimp only at hh
    linarith

/-- ONE fixed L satisfying the uniform width bound works before every finite cutoff.
The total factories and pressures are constructed before any tag is queried. -/
theorem exists_family {q L B : ℝ} (hq : 3 ≤ q)
    (hb : ∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) (N : ℕ) :
    ∃ e : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q (by linarith : 1 < q) (initial q L B p),
      (∀ p, Theorem12EvolutionConclusions (e p)) ∧ TagData e ∧ PartitionData e ∧ FactoryData e ∧ MomentData e ∧
      Continuous (fun z : Parameters q L B N × Icc (0 : ℝ) 1 => normalizedCenters (q := q) (L := L) (B := B) (N := N) (hq := by linarith) e z.1 z.2) ∧
      Continuous (fun z : Parameters q L B N × Icc (0 : ℝ) 1 => unstable (q := q) (L := L) (B := B) (N := N) (hq := by linarith) e z.1 z.2) ∧
      ∀ p : Parameters q L B N, unstable (q := q) (L := L) (B := B) (N := N) (hq := by linarith) e p 0 = p.val := by
  have hq₁ : 1 < q := by linarith
  obtain ⟨e,he,hTag,hPart,hFactory⟩ := exists_models hq₁ hb (N := N)
  have hC := continuous_normalizedCenters (hq₁ := hq₁) hq hb e
  refine ⟨e,he,hTag,hPart,hFactory,moment_data hTag,hC,?_,fun p => funext (fun n => unstable_initial hb hTag p n)⟩
  apply continuous_pi
  intro n
  exact ContinuousUnstableObservable.continuous_value.comp
    (continuous_fst.comp (CenteredChart.axesCLM.continuous.comp ((continuous_apply n).comp hC)))

end EulerLean.Patch.QuietHierarchyEulerParameterFamily
