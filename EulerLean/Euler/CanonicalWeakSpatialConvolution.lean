import EulerLean.Euler.CanonicalWeakVorticitySlices
import EulerLean.Euler.CanonicalWeakVorticitySupport
import EulerLean.Euler.TruncatedCanonicalConvolution

/-!
# Actual weak vorticity defines the canonical field through one spatial cutoff

Source PDF65, the canonical-identification passage. The weak limit is the
ORIGINAL spacetime L2 class supplied by the actual finite Euler fields.
Its genuine a.e.-time L1/Lq bounds and common physical carrier are DERIVED
from the actual MP data and weak pairings. A single cutoff radius is fixed
from the observation ball and those common bounds, before every time/point.

Spatial L1-kernel Young gives a genuine spacetime L2 averaged field. The
original singular canonical integral is absolutely integrable at EVERY
point of each good time slice, and the static cutoff identity identifies
it with that actual average on the observation ball. No limiting carrier,
slice norm, canonical integral or Young conclusion is an extra premise.

This identifies the canonical field OF the weak vorticity. Showing that it
is the SAME velocity limit still requires passing the weak averaging
pairings; no such identity or full Lagrangian evolution is claimed here.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakSpatialConvolution
open Set Filter MeasureTheory Measure CompactLabelTransport BoundedEulerTransport BoundedEulerTimeAverages
open scoped ENNReal Topology

theorem actual_limit_average {q M R r : ℝ} (hq : 3≤q)
    (w₀ : ℕ → Plane → ℝ) (h1 : ∀ n, MemLp (w₀ n) 1 volume)
    (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n a, a∉Metric.closedBall (0:Plane) R → w₀ n a=0)
    (X : ℕ → ℕ → ℝ → C(Labels R,Plane))
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal+
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak : ∀ f : Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n)
        (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    let k := TruncatedCanonicalConvolution.cutoff (r+max (BoundedEulerSupport.supportRadius q M R) 0+1)
    MemLp (SpacetimeSpatialConvolution.convolve k (w:ℝ×Plane → ℝ)) 2 WeakEquation.spacetimeVolume ∧
      ∀ᵐ t ∂timeMeasure, ∀ x∈Metric.ball (0:Plane) r,
        Integrable (fun y:Plane => w (t,x-y) • k y) volume ∧
          canonicalVelocity (fun y => w (t,y)) x=
            SpacetimeSpatialConvolution.convolve k (w:ℝ×Plane → ℝ) (t,x) := by
  dsimp only
  let ρ := r+max (BoundedEulerSupport.supportRadius q M R) 0+1
  let k := TruncatedCanonicalConvolution.cutoff ρ
  have hyoung : ∀ (κ : Measure (ℝ×Plane)), κ=timeMeasure.prod volume →
      ∀ f : Lp ℝ 2 κ, MemLp (SpacetimeSpatialConvolution.convolve k (f:ℝ×Plane → ℝ)) 2 κ := by
    intro κ hκ
    subst κ
    intro f
    exact (SpacetimeSpatialConvolution.young_bound_and_integrable
      (TruncatedCanonicalConvolution.stronglyMeasurable_cutoff ρ)
      (TruncatedCanonicalConvolution.integrable_cutoff ρ) f).2.1
  refine ⟨hyoung _ Flow.spacetimeVolume_eq_restrictedTime_prod w,?_⟩
  have hLp := CanonicalWeakVorticitySlices.limit_l1_lq_slices w₀ h1 hTop hs X hX hq hM hweak
  let W : ℝ×Plane → ℝ := w
  have hcarrier : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂volume,
      x∉Metric.closedBall (0:Plane) (BoundedEulerSupport.supportRadius q M R) → W (t,x)=0 := by
    have hh := CanonicalWeakVorticitySupport.limit_support hq w₀ h1 hTop hs X hX hM hweak
    change ∀ᵐ z ∂WeakEquation.spacetimeVolume,
      z.2∉Metric.closedBall (0:Plane) (BoundedEulerSupport.supportRadius q M R) → W z=0 at hh
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hh
    exact ae_ae_of_ae_prod hh
  filter_upwards [hLp,hcarrier] with t ht hsupp
  intro x hx
  exact TruncatedCanonicalConvolution.canonical_eq (by linarith : 2<q) ht.1.1 ht.2.1 hsupp hx

end EulerLean.Euler.CanonicalWeakSpatialConvolution
