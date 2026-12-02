import EulerLean.Patch.CompactStreamClusterFlow
import EulerLean.Euler.PrescribedPatchWeakTransport

/-!
# The SAME physical tag is transported by its prescribed compact exterior

Source PDF86–87, before applying the prescribed-exterior uniqueness step.
The original velocity and interval RLF may be arbitrary. Actual exact
transport of a nonnegative bounded L1 initial density, genuine joint tag
AE measurability and agreement ONLY where the current tag is active give
an actual auxiliary RLF for canonical(epsilon*mu)+J grad_x Pe, on the
ORIGINAL positive physical interval. The SAME original tag is exactly
transported by the new maps. No auxiliary transport is assumed.

The existing finite-cluster compact-stream construction is specialized
to ONE component. It derives the current strong L1/L3 paths, conserved
finite norms, the stream vorticity Delta Pe/(2*pi), auxiliary MP flow,
true global speed and Osgood modulus. Genuine weighted skew-MP/Fubini
and AC-ODE uniqueness compare ONLY initially active labels. The actual
nonnegative equal-mass transfer proves full per-time exact transport.

The actual everywhere canonical sum identity converts the CONSTRUCTED
auxiliary flow to the literal physical drift. It does not change the
original maps' velocity globally. Signed density transport is then
proved by literal scalar multiplication, retaining every physical
factor. ONE conull label set precedes ALL physical times in the returned
active path agreement; exact transport remains per-time spatial AE.

The pointwise carrier-only corollary proves its product-AE agreement
using the genuine time-slab measure. Joint tag measurability is honest
source regularity for the weighted Fubini step, not an assumed current
Lp path. No original velocity bound/modulus, current path/carrier/norm,
centroid, desired PDE, auxiliary flow or transport oracle is supplied.
Unit mass and compact initial support are allowed source data but not
needed for this construction. Analytic contour transport and its later
uniqueness identification remain separate. No private proof is adapted.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorTagTransport
open Set Filter MeasureTheory Euler
open scoped Topology

def density (ε : ℝ) (μ : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : ℝ := ε*μ t x

theorem exists_auxiliary {T : ℝ} (hT : 0 < T) (ε : ℝ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐa∂(volume : Measure Plane),0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (hfield : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2 ≠ 0 → u p.1 p.2=canonicalVelocity (density ε μ p.1) p.2+
        StreamTestDerivatives.streamTest Pe p) :
    ∃ Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T
        (PrescribedPatchWeakTransport.drift (density ε μ) (StreamTestDerivatives.streamTest Pe)) Z Q ∧
      Flow.ExactTransportOn T μ μ₀ Z ∧
      Flow.ExactTransportOn T (density ε μ) (ε • μ₀) Z ∧
      ∀ᵐa∂(volume : Measure Plane),μ₀ a ≠ 0 → ∀t∈Icc (0 : ℝ) T,X t a=Z t a := by
  let eps : Unit → ℝ := fun _=>ε
  let m : Unit → ℝ → Plane → ℝ := fun _=>μ
  let m₀ : Unit → Plane → ℝ := fun _=>μ₀
  have hcluster : ClusterVarianceDynamics.clusterVorticity eps m=density ε μ := by
    funext t x
    simp only [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity,eps,m,density,
      Fintype.sum_unique]
  have htr : ∀i : Unit,Flow.ExactTransportOn T (m i) (m₀ i) X := fun _=>htransport
  have h₁ : ∀i : Unit,MemLp (m₀ i) 1 volume := fun _=>h1
  have hT₀ : ∀i : Unit,MemLp (m₀ i) ⊤ volume := fun _=>hTop
  have hpos₀ : ∀i : Unit,∀ᵐa∂(volume : Measure Plane),0 ≤ m₀ i a := fun _=>hpos
  have hM : ∀i : Unit,AEMeasurable (Function.uncurry (m i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := fun _=>hμ
  have hf : ∀i : Unit,∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      m i p.1 p.2 ≠ 0 → u p.1 p.2=canonicalVelocity
        (ClusterVarianceDynamics.clusterVorticity eps m p.1) p.2+StreamTestDerivatives.streamTest Pe p := by
    intro i
    simpa only [hcluster,m] using hfield
  obtain ⟨Z,Q,haux,htrans,hactive,_⟩ := CompactStreamClusterFlow.exists_regularFlow_and_transport
    hT eps hflow htr h₁ hT₀ hpos₀ hM hPe hcPe hf
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      canonicalVelocity (ClusterCompactStreamVorticity.vorticity eps m Pe t) x=
        PrescribedPatchWeakTransport.drift (density ε μ) (StreamTestDerivatives.streamTest Pe) t x := by
    have hh := (ClusterCompactStreamVorticity.canonicalVelocity_at eps hflow htr h₁ hT₀ hPe hcPe ht x).2
    simpa only [hcluster,PrescribedPatchWeakTransport.drift] using hh
  have haux' : Flow.IsInvertibleRegularLagrangianFlowOn T
      (PrescribedPatchWeakTransport.drift (density ε μ) (StreamTestDerivatives.streamTest Pe)) Z Q := by
    refine ⟨haux.measurable,haux.inverse_at,?_⟩
    filter_upwards [haux.trajectories] with a ha
    refine ⟨ha.1,ha.2.1,?_⟩
    filter_upwards [ha.2.2,ae_restrict_mem measurableSet_Ioo] with t ht htt
    rwa [he t (Ioo_subset_Icc_self htt)] at ht
  refine ⟨Z,Q,haux',htrans (),?_,?_⟩
  · intro t ht
    filter_upwards [htrans () t ht] with a ha
    change μ t (Z t a)=μ₀ a at ha
    change ε*μ t (Z t a)=ε*μ₀ a
    rw [ha]
  · exact hactive.mono (fun a ha=>ha ())

theorem exists_auxiliary_of_pointwise {T : ℝ} (hT : 0 < T) (ε : ℝ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐa∂(volume : Measure Plane),0 ≤ μ₀ a)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T,∀x,μ t x ≠ 0 →
      u t x=canonicalVelocity (density ε μ t) x+StreamTestDerivatives.streamTest Pe (t,x)) :
    ∃ Z Q : ℝ → Plane → Plane,
      Flow.IsInvertibleRegularLagrangianFlowOn T
        (PrescribedPatchWeakTransport.drift (density ε μ) (StreamTestDerivatives.streamTest Pe)) Z Q ∧
      Flow.ExactTransportOn T μ μ₀ Z ∧
      Flow.ExactTransportOn T (density ε μ) (ε • μ₀) Z ∧
      ∀ᵐa∂(volume : Measure Plane),μ₀ a ≠ 0 → ∀t∈Icc (0 : ℝ) T,X t a=Z t a := by
  apply exists_auxiliary hT ε hflow htransport h1 hTop hpos hμ hPe hcPe
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
  exact hfield p.1 hp p.2

end EulerLean.Patch.PrescribedExteriorTagTransport
