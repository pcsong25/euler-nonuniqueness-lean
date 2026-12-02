import EulerLean.Patch.RadialGauge
import EulerLean.Foundation.SublevelTransport

/-!
# Literal radial-domain transport from actual boundary trajectories

The genuine positive periodic radial gauge derives all continuous scalar
paths and identifies the actual contour ranges with its unit level sets.
The proved injective-map/IVT calculus then gives pointwise constant-density
indicator transport for the ORIGINAL RadialDomain.domain. Actual bijective
maps also give exact equality of the domain images.

These are explicit geometric adapters. The displayed path continuity,
injectivity and transported contour-range equality are hypotheses, to be
constructed from the actual analytic boundary characteristics and actual
canonical flow. No flow existence, measure preservation, boundary PDE,
analytic-patch transport or complete Lemma3.4 is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.RadialGaugeTransport
open Set Euler RadialGauge

variable {R : ℝ → Real.Angle → ℝ} {X : ℝ → Plane → Plane} {m T : ℝ}

lemma path_and_level_images (hR : Continuous (Function.uncurry R)) (hm : 0 < m)
    (hLower : ∀ t θ, m ≤ R t θ)
    (hpath : ∀ x, ContinuousOn (fun t ↦ X t x) (Icc 0 T))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T,
      X t '' Set.range (RadialDomain.contour (fun θ ↦ R 0 θ)) =
        Set.range (RadialDomain.contour (fun θ ↦ R t θ))) :
    (∀ x, ContinuousOn (fun t ↦ gauge R t (X t x)) (Icc 0 T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        X t '' {x | gauge R 0 x = 1} = {x | gauge R t x = 1} := by
  have hpos : ∀ t θ, 0 < R t θ := fun t θ ↦ hm.trans_le (hLower t θ)
  refine ⟨fun x ↦ (RadialGauge.continuous hR hm hLower).comp_continuousOn
    (continuousOn_id.prodMk (hpath x)), ?_⟩
  intro t ht
  rw [level_eq_range_contour hpos 0,level_eq_range_contour hpos t]
  exact hBoundary t ht

theorem domain_image (hR : Continuous (Function.uncurry R)) (hm : 0 < m)
    (hLower : ∀ t θ, m ≤ R t θ)
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Function.Bijective (X t))
    (hpath : ∀ x, ContinuousOn (fun t ↦ X t x) (Icc 0 T))
    (hzero : ∀ x, X 0 x = x)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T,
      X t '' Set.range (RadialDomain.contour (fun θ ↦ R 0 θ)) =
        Set.range (RadialDomain.contour (fun θ ↦ R t θ))) :
    ∀ t ∈ Icc (0 : ℝ) T,
      X t '' RadialDomain.domain (fun θ ↦ R 0 θ) =
        RadialDomain.domain (fun θ ↦ R t θ) := by
  have hpos : ∀ t θ, 0 < R t θ := fun t θ ↦ hm.trans_le (hLower t θ)
  have hsets (s : ℝ) : {x | gauge R s x < 1} = RadialDomain.domain (fun θ ↦ R s θ) := by
    ext x
    exact lt_one_iff_mem_domain hpos s x
  obtain ⟨hc,hb⟩ := path_and_level_images hR hm hLower hpath hBoundary
  intro t ht
  rw [←hsets 0,←hsets t]
  exact SublevelTransport.sublevel_image hX hc hzero hb t ht

theorem indicator_transport {F : Type*} [Zero F]
    (hR : Continuous (Function.uncurry R)) (hm : 0 < m)
    (hLower : ∀ t θ, m ≤ R t θ)
    (hX : ∀ t ∈ Icc (0 : ℝ) T, Function.Injective (X t))
    (hpath : ∀ x, ContinuousOn (fun t ↦ X t x) (Icc 0 T))
    (hzero : ∀ x, X 0 x = x)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T,
      X t '' Set.range (RadialDomain.contour (fun θ ↦ R 0 θ)) =
        Set.range (RadialDomain.contour (fun θ ↦ R t θ))) (v : F) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      (RadialDomain.domain (fun θ ↦ R t θ)).indicator (fun _ ↦ v) (X t x) =
        (RadialDomain.domain (fun θ ↦ R 0 θ)).indicator (fun _ ↦ v) x := by
  have hpos : ∀ t θ, 0 < R t θ := fun t θ ↦ hm.trans_le (hLower t θ)
  have hsets (s : ℝ) : {x | gauge R s x < 1} = RadialDomain.domain (fun θ ↦ R s θ) := by
    ext x
    exact lt_one_iff_mem_domain hpos s x
  obtain ⟨hc,hb⟩ := path_and_level_images hR hm hLower hpath hBoundary
  intro t ht x
  rw [←hsets 0,←hsets t]
  exact SublevelTransport.indicator_transport hX hc hzero hb v t ht x

end EulerLean.Patch.RadialGaugeTransport
