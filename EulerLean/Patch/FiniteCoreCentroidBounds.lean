import EulerLean.Euler.TaggedCentroidC1
import EulerLean.Euler.CanonicalBounds

/-!
# Actual finite Euler core tags: centroids, mass and uniform speed

Source PDF73–74, the physical inputs to the fixed-observable argument.
The tags are the ORIGINAL normalized translated index-zero disks carried
by the actual stored Euler flow. Genuine MP/inverse transport derives
EVERY-time L1 membership, nonnegativity and unit mass. The actual strong
finite-q classes and exact norm conservation give one N-independent
canonical speed from a common initial L1+Lq bound, with no uniform
vorticity essential-supremum bound.

True weighted velocity integrability precedes the mean bound. The proved
actual tagged-centroid C1 construction and finite Pi calculus supply one
configuration extension, its literal initial centers, actual closed-time
centroid values and derivatives equal to the original velocity averages.
No current tag norm, mass, velocity bound, centroid jet or configuration
regularity is assumed. Actual finite Euler evolutions and disk transport
remain genuine inputs; this does not construct the instability family.
-/

noncomputable section
namespace EulerLean.Patch.FiniteCoreCentroidBounds
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal

def speed (q M : ℝ) : ℝ := (kernelConjugateConstant q+1)*M

theorem tag_properties {q : ℝ} {hq₁ : 1 < q} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq₁ w₀) {η : ℝ} (hη : 0 < η) (a : Plane)
    {μ : ℝ → Plane → ℝ}
    (ht : Flow.ExactTransport μ (TranslatedDiskLp.density η a) e.flow)
    {t : ℝ} (htt : t ∈ Icc (0 : ℝ) 1) :
    Integrable (μ t) volume ∧ (∀ᵐx∂(volume : Measure Plane),0 ≤ μ t x) ∧ (∫x,μ t x)=1 := by
  have hinit := TranslatedDiskLp.memLp η a 1
  have hi := (Invariants.memLp_and_eLpNorm_at_every_time e.regularLagrangianFlow ht hinit t htt).1
  have he : μ t=ᵐ[volume](TranslatedDiskLp.density η a ∘ e.inverseFlow t) :=
    ((e.regularLagrangianFlow.inverse_at t htt).transport_iff _ _).mp (ht t htt)
  have hpos : ∀ᵐx∂(volume : Measure Plane),0 ≤ μ t x := by
    filter_upwards [he] with x hx
    rw [hx]
    exact DiskDensity.density_nonneg _ _
  have hm := (Invariants.casimirs_at_every_time e.regularLagrangianFlow ht id
    (memLp_one_iff_integrable.mp hinit) t htt).2
  have hmass : (∫x,TranslatedDiskLp.density η a x)=1 := by
    simpa only [TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using
      InitialClusterEnergy.integral_translatedDensity hη a
  exact ⟨memLp_one_iff_integrable.mp hi,hpos,hm.trans hmass⟩

theorem velocity_bound {q M : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq₁ w₀) (h1 : MemLp w₀ 1 volume)
    (hM : (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐx∂(volume : Measure Plane),‖e.velocity t x‖ ≤ speed q M := by
  have hnorm1 := Invariants.eLpNorm_at_every_time e.regularLagrangianFlow e.exactTransport h1.aestronglyMeasurable 1 t ht
  have hnormq := Invariants.eLpNorm_at_every_time e.regularLagrangianFlow e.exactTransport h1.aestronglyMeasurable (ENNReal.ofReal q) t ht
  have hMc : (eLpNorm (e.vorticity t) 1 volume).toReal+
      (eLpNorm (e.vorticity t) (ENNReal.ofReal q) volume).toReal ≤ M := by
    rwa [hnorm1,hnormq]
  have hb : ∀ x,‖canonicalVelocity (e.vorticity t) x‖ ≤ speed q M :=
    norm_canonicalVelocity_le_of_norms_le (by linarith : 2 < q)
      (e.vorticity_l1.memLp t ht) (e.vorticity_lp.memLp t ht) hMc
  filter_upwards [e.canonical t ht] with x hx
  rw [hx.2]
  exact hb x

theorem norm_mean_le {q M : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq₁ w₀) (h1 : MemLp w₀ 1 volume)
    (hM : (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {η : ℝ} (hη : 0 < η) (a : Plane) {μ : ℝ → Plane → ℝ}
    (ht : Flow.ExactTransport μ (TranslatedDiskLp.density η a) e.flow)
    {t : ℝ} (htt : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x=>μ t x • e.velocity t x) volume ∧
      ‖∫x,μ t x • e.velocity t x‖ ≤ speed q M := by
  obtain ⟨hμ,hpos,hmass⟩ := tag_properties e hη a ht htt
  have hu : AEStronglyMeasurable (e.velocity t) volume :=
    (aestronglyMeasurable_canonicalVelocity (e.vorticity_l1.memLp t htt).aestronglyMeasurable).congr
      ((e.canonical t htt).mono fun x hx => hx.2.symm)
  have hb := velocity_bound hq e h1 hM htt
  have hI := hμ.smul_bdd (speed q M) hu hb
  have hh : ‖∫x,μ t x • e.velocity t x‖ ≤ ∫x,speed q M*μ t x :=
    norm_integral_le_of_norm_le (hμ.const_mul (speed q M)) (by
    filter_upwards [hpos,hb] with x hx hux
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hux hx).trans_eq (mul_comm _ _))
  rw [integral_const_mul,hmass,mul_one] at hh
  exact ⟨hI,hh⟩

theorem exists_configuration {q M : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq₁ w₀) (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    (hM : (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {η : ℝ} (hη : 0 < η) (a : Fin 4 → Plane) {μ : Fin 4 → ℝ → Plane → ℝ}
    (ht : ∀ i,Flow.ExactTransport (μ i) (TranslatedDiskLp.density η (a i)) e.flow) :
    ∃ B : ℝ → Fin 4 → Plane,ContDiff ℝ 1 B ∧ B 0=a ∧
      (∀ t ∈ Icc (0 : ℝ) 1,B t=fun i=>∫x,μ i t x • x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,HasDerivAt B (fun i=>∫x,μ i t x • e.velocity t x) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,‖fun i=>∫x,μ i t x • e.velocity t x‖ ≤ speed q M := by
  have hi (i : Fin 4) := TaggedCentroidC1.exists_centroid_extension hq e h1 hTop hη (a i) (ht i)
  choose C hC hCv hCd hCon using hi
  let B (t : ℝ) (i : Fin 4) := C i t
  refine ⟨B,contDiff_pi.mpr hC,?_,?_,?_,?_⟩
  · funext i
    exact (hCv i 0 (by norm_num)).trans (TaggedCentroidC1.centroid_initial e hη (a i) (ht i))
  · intro t htt
    exact funext (fun i=>hCv i t htt)
  · intro t htt
    exact hasDerivAt_pi.mpr (fun i=>hCd i t htt)
  · intro t htt
    exact (pi_norm_le_iff_of_nonempty _).mpr (fun i=>(norm_mean_le hq e h1 hM hη (a i) (ht i) htt).2)

end EulerLean.Patch.FiniteCoreCentroidBounds
