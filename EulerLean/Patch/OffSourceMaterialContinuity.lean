import EulerLean.Patch.OffSourceGradientOperatorTransport
import EulerLean.Patch.CompactScalarExtension
import EulerLean.Foundation.MovingL1CarrierIntegral

/-!
# Genuine continuity of the original off-source material rate

Source PDF p.31, the temporal regularity step following the transport FTC.
The actual reciprocal-cube operator is continuous away from the pole.
A primary smooth cutoff on the compact active pair tube constructs a
continuous test agreeing with the ORIGINAL second kernel derivative on
all active source points. Its spatial projection is a genuine compact
essential carrier. Strong L1 density continuity and actual joint velocity
continuity then give integrability at EVERY parameter and continuity of
the original operator-valued material rate.

The parameter space is arbitrary. The velocity and observer direction are
actual continuous inputs; continuity of the rate, a time derivative and
joint spacetime smoothness are not assumptions. This module does not by
itself construct Euler velocity continuity or claim C-infinity regularity.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceMaterialContinuity
open Set Filter MeasureTheory Euler KernelSecondOperator
open scoped Topology

/-- The actual reciprocal-cube operator is continuous at every nonzero pole distance. -/
theorem continuousAt_secondOperator {x : Plane} (hx : x ≠ 0) :
    ContinuousAt secondOperator x := by
  have hc : ContinuousAt (fun z : Plane => 2*Complex.I/(star z)^3) x :=
    continuousAt_const.div (Complex.continuous_conj.continuousAt.pow 3)
      (pow_ne_zero 3 (star_ne_zero.mpr hx))
  exact (((ContinuousLinearMap.compL ℝ Plane Plane (Plane →L[ℝ] Plane)) antiLinearMap).continuous.continuousAt).comp
    (KernelGradientCancellation.continuous_antiLinear.continuousAt.comp hc)

/-- A smooth compact cutoff inside the genuine off-pole region produces
one globally continuous operator field agreeing on the active tube. -/
theorem exists_cutoff_secondOperator {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal) :
    ∃ H : Plane × Plane → (Plane →L[ℝ] (Plane →L[ℝ] Plane)),
      Continuous H ∧ ∀ p ∈ K, H p=secondOperator (p.1-p.2) := by
  obtain ⟨χ,U,hχ,_hc,hsupp,_hrange,_hU,hKU,_hUS,he⟩ :=
    CompactScalarExtension.exists_smooth_cutoff hK
      OffSourceGradientTransport.isOpen_offDiagonal hgap
  let H (p : Plane × Plane) := χ p • secondOperator (p.1-p.2)
  refine ⟨H,continuous_iff_continuousAt.mpr (fun p => ?_),?_⟩
  · by_cases hp : p ∈ OffSourceGradientTransport.offDiagonal
    · have hs : ContinuousAt (fun q : Plane × Plane => q.1-q.2) p :=
        continuous_fst.continuousAt.sub continuous_snd.continuousAt
      have hD : ContinuousAt (fun q : Plane × Plane => secondOperator (q.1-q.2)) p :=
        (continuousAt_secondOperator (x := p.1-p.2) hp).comp (f := fun q : Plane × Plane => q.1-q.2) hs
      exact hχ.continuous.continuousAt.smul hD
    · have hz : χ =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hm => hp (hsupp hm))
      have hzero : (fun _ : Plane × Plane => (0 : Plane →L[ℝ] (Plane →L[ℝ] Plane))) =ᶠ[𝓝 p] H := by
        filter_upwards [hz] with q hq
        change χ q=0 at hq
        ext v w
        simp [H,hq]
      exact continuousAt_const.congr hzero
  · intro p hp
    dsimp only [H]
    rw [he (hKU hp),one_smul]

variable {A : Type*} [TopologicalSpace A]

/-- Genuine row integrability and continuity of the ORIGINAL material
rate from a strong L1 source path and actual continuous observer/velocity
parameters. The compact active pair tube supplies the pole cutoff. -/
theorem continuous_material_rate {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    (μ : A → Plane → ℝ) (hμ : ∀ t, MemLp (μ t) 1 volume)
    (hμc : Continuous (fun t => (hμ t).toLp (μ t)))
    (a b : A → Plane) (ha : Continuous a) (hb : Continuous b)
    (u : A → Plane → Plane) (hu : Continuous (Function.uncurry u))
    (hTube : ∀ t, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    (∀ t, Integrable (ExteriorMaterialRate.materialDensity (μ t) (a t) (b t) (u t)) volume) ∧
      Continuous (fun t => ∫ y, ExteriorMaterialRate.materialDensity (μ t) (a t) (b t) (u t) y) := by
  obtain ⟨H,hH,heH⟩ := exists_cutoff_secondOperator hK hgap
  let D : Set Plane := Prod.snd '' K
  have hD : IsCompact D := hK.image continuous_snd
  have hs (t : A) : ∀ᵐ y ∂(volume : Measure Plane), y ∉ D → μ t y=0 := by
    filter_upwards [hTube t] with y hy hn
    by_contra hz
    exact hn ⟨(a t,y),hy hz,rfl⟩
  let F (t : A) (y : Plane) := H (a t,y) (b t-u t y)
  have hFc : Continuous (Function.uncurry F) :=
    (hH.comp ((ha.comp continuous_fst).prodMk continuous_snd)).clm_apply
      ((hb.comp continuous_fst).sub hu)
  have hh := MovingL1CarrierIntegral.continuous_weighted hD μ hμ hμc hs F hFc
  have he (t : A) : (fun y => μ t y • F t y) =ᵐ[volume]
      ExteriorMaterialRate.materialDensity (μ t) (a t) (b t) (u t) := by
    filter_upwards [hTube t] with y hy
    by_cases hz : μ t y=0
    · ext v
      simp [hz,ExteriorMaterialRate.materialDensity]
    · dsimp only [F,ExteriorMaterialRate.materialDensity]
      rw [heH _ (hy hz),KernelSecondDifference.fderiv_fderiv_kernel (hgap (hy hz))]
  exact ⟨fun t => (hh.1 t).congr (he t),hh.2.congr (fun t => integral_congr_ae (he t))⟩

end EulerLean.Patch.OffSourceMaterialContinuity
