import EulerLean.Patch.OffSourceGradientOperatorTransport
import EulerLean.Patch.CompactScalarExtension
import EulerLean.Foundation.MovingL1CarrierIntegral

/-!
# Original off-source velocity material-row continuity

The source PDF pp.31--32 velocity prerequisite for (4.5), including
order zero. ONE actual compact active pair tube constructs a genuine
continuous cutoff of the ORIGINAL DK. Actual strong L1 source classes
and joint C0 physical velocity first give weighted mu(v-u) L1, then
original DK material-row integrability and C0 of its actual integral.
No temporal derivative, rate, analytic field, jet, Top height or norm
bound is supplied or inferred.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceVelocityContinuity
open Set Filter MeasureTheory Euler KernelGradient
open scoped Topology

/-- The literal original first kernel derivative row. -/
def density (mu : Plane → ℝ) (x v : Plane) (u : Plane → Plane) (y : Plane) : Plane :=
  mu y • (fderiv ℝ kernel (x-y)) (v-u y)

/-- The actual reciprocal-square operator is continuous away from the pole. -/
theorem continuousAt_gradient {x : Plane} (hx : x ≠ 0) : ContinuousAt gradient x := by
  have hc : ContinuousAt (fun z : Plane => -Complex.I/(star z)^2) x :=
    continuousAt_const.div (Complex.continuous_conj.continuousAt.pow 2)
      (pow_ne_zero 2 (star_ne_zero.mpr hx))
  exact KernelGradientCancellation.continuous_antiLinear.continuousAt.comp hc

/-- A smooth compact cutoff inside the genuine off-pole region produces
one globally continuous operator field agreeing on the active tube. -/
theorem exists_cutoff_gradient {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal) :
    ∃ H : Plane × Plane → (Plane →L[ℝ] Plane),
      Continuous H ∧ ∀ p ∈ K, H p=gradient (p.1-p.2) := by
  obtain ⟨χ,U,hχ,_hc,hsupp,_hrange,_hU,hKU,_hUS,he⟩ :=
    CompactScalarExtension.exists_smooth_cutoff hK
      OffSourceGradientTransport.isOpen_offDiagonal hgap
  let H (p : Plane × Plane) := χ p • gradient (p.1-p.2)
  refine ⟨H,continuous_iff_continuousAt.mpr (fun p => ?_),?_⟩
  · by_cases hp : p ∈ OffSourceGradientTransport.offDiagonal
    · have hs : ContinuousAt (fun q : Plane × Plane => q.1-q.2) p :=
        continuous_fst.continuousAt.sub continuous_snd.continuousAt
      have hD : ContinuousAt (fun q : Plane × Plane => gradient (q.1-q.2)) p :=
        (continuousAt_gradient (x := p.1-p.2) hp).comp (f := fun q : Plane × Plane => q.1-q.2) hs
      exact hχ.continuous.continuousAt.smul hD
    · have hz : χ =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hm => hp (hsupp hm))
      have hzero : (fun _ : Plane × Plane => (0 : Plane →L[ℝ] Plane)) =ᶠ[𝓝 p] H := by
        filter_upwards [hz] with q hq
        change χ q=0 at hq
        ext v
        simp [H,hq]
      exact continuousAt_const.congr hzero
  · intro p hp
    dsimp only [H]
    rw [he (hKU hp),one_smul]

variable {A : Type*} [TopologicalSpace A]

/-- Genuine row integrability and continuity of the ORIGINAL material
rate from a strong L1 source path and actual continuous observer/velocity
parameters. The compact active pair tube supplies the pole cutoff. -/
theorem continuous_velocity_rate {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    (μ : A → Plane → ℝ) (hμ : ∀ t, MemLp (μ t) 1 volume)
    (hμc : Continuous (fun t => (hμ t).toLp (μ t)))
    (a b : A → Plane) (ha : Continuous a) (hb : Continuous b)
    (u : A → Plane → Plane) (hu : Continuous (Function.uncurry u))
    (hTube : ∀ t, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    (∀ t, Integrable (fun y : Plane => μ t y • (b t-u t y)) volume) ∧
      (∀ t, Integrable (density (μ t) (a t) (b t) (u t)) volume) ∧
      Continuous (fun t => ∫ y, density (μ t) (a t) (b t) (u t) y) := by
  obtain ⟨H,hH,heH⟩ := exists_cutoff_gradient hK hgap
  let D : Set Plane := Prod.snd '' K
  have hD : IsCompact D := hK.image continuous_snd
  have hs (t : A) : ∀ᵐ y ∂(volume : Measure Plane), y ∉ D → μ t y=0 := by
    filter_upwards [hTube t] with y hy hn
    by_contra hz
    exact hn ⟨(a t,y),hy hz,rfl⟩
  have hw := MovingL1CarrierIntegral.continuous_weighted hD μ hμ hμc hs
    (fun t y => b t-u t y) ((hb.comp continuous_fst).sub hu)
  let F (t : A) (y : Plane) := H (a t,y) (b t-u t y)
  have hFc : Continuous (Function.uncurry F) :=
    (hH.comp ((ha.comp continuous_fst).prodMk continuous_snd)).clm_apply
      ((hb.comp continuous_fst).sub hu)
  have hh := MovingL1CarrierIntegral.continuous_weighted hD μ hμ hμc hs F hFc
  have he (t : A) : (fun y => μ t y • F t y) =ᵐ[volume]
      density (μ t) (a t) (b t) (u t) := by
    filter_upwards [hTube t] with y hy
    by_cases hz : μ t y=0
    · simp [hz,density]
    · dsimp only [F,density]
      rw [heH _ (hy hz),KernelGradient.fderiv_kernel (hgap (hy hz))]
  exact ⟨hw.1,fun t => (hh.1 t).congr (he t),hh.2.congr (fun t => integral_congr_ae (he t))⟩

end EulerLean.Patch.OffSourceVelocityContinuity
