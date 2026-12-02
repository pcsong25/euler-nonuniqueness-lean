import EulerLean.Patch.ClusterLocalStream
import EulerLean.Euler.StreamTestDerivatives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A genuine compact solenoidal extension of the local exterior field

The source field is smooth and divergence free only near its closed
moving 2r tubes. The proved local-stream construction first supplies ONE
actual scalar primitive near the closed r tubes. A genuine smooth scalar
cutoff makes that primitive compactly supported while preserving it on
an OPEN neighborhood of the whole compact tube. Taking its ACTUAL spatial
stream gives a globally smooth compact field, with true divergence zero
everywhere and agreement, including the full first jet, near the tube.
The subsequent analytic application may use internal radius r/2; no
larger original neighborhood is required.

Compactness also gives actual finite global bounds and spatial Lipschitz
constants. These are qualitative constants chosen after the field data.
This does NOT identify global regular Lagrangian flows or physical patch
transport from support-only field agreement. The weighted Fubini/AC
trajectory comparison needed for that localization remains separate.
No canonical inversion, Euler equation, or global curl-free claim is made.
-/

noncomputable section
namespace EulerLean.Patch.CompactExteriorExtension

open Set Filter Euler
open scoped NNReal Topology

abbrev SpaceTime := ℝ × Plane

/-- Actual global field and derivative bounds follow from compactness;
the primary mean-value theorem then gives genuine Lipschitz constants. -/
theorem global_bounds {W : SpaceTime → Plane}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hc : HasCompactSupport W) :
    ∃ U ≥ 0, ∃ L : ℝ≥0,
      (∀ p, ‖W p‖ ≤ U) ∧ (∀ p, ‖fderiv ℝ W p‖ ≤ L) ∧
      LipschitzWith L W ∧ ∀ t : ℝ, LipschitzWith L (fun x : Plane => W (t, x)) := by
  obtain ⟨U, hU⟩ := hc.exists_bound_of_continuous hW.continuous
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hW.continuous_fderiv (by simp))
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hD (p : SpaceTime) : ‖fderiv ℝ W p‖ ≤ L := (hC p).trans (le_max_left _ _)
  have hLip : LipschitzWith L W := lipschitzWith_of_nnnorm_fderiv_le
    (hW.differentiable (by simp)) (fun p => by exact_mod_cast hD p)
  refine ⟨max U 0, le_max_right _ _, L, fun p => (hU p).trans (le_max_left _ _), hD, hLip, ?_⟩
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist x y)] using
    hLip.dist_le_mul (t, x) (t, y)

/-- All global extension properties are constructed from actual local
source data. The original field V is retained on a genuine open tube. -/
theorem exists_compact_exterior {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {T r ell : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖b i t - b j t‖)
    {V : SpaceTime → Plane} {S : Set SpaceTime} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S)
    (hdiv : ∀ p ∈ S,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (p.1, z)) p.2).toLinearMap = 0)
    (hTube : ClusterSupportTube.tube b T (2 * r) ⊆ S) :
    ∃ (Pe : SpaceTime → ℝ) (W : SpaceTime → Plane) (N : Set SpaceTime),
      ContDiff ℝ (⊤ : ℕ∞) Pe ∧ HasCompactSupport Pe ∧
      W = StreamTestDerivatives.streamTest Pe ∧
      ContDiff ℝ (⊤ : ℕ∞) W ∧ HasCompactSupport W ∧
      tsupport W ⊆ tsupport Pe ∧ tsupport Pe ⊆ S ∧
      IsOpen N ∧ ClusterSupportTube.tube b T r ⊆ N ∧ N ⊆ S ∧
      EqOn W V N ∧ EqOn (fderiv ℝ W) (fderiv ℝ V) N ∧
      (∀ p : SpaceTime,
        LinearMap.trace ℝ Plane (fderiv ℝ (fun z => W (p.1, z)) p.2).toLinearMap = 0) ∧
      ∃ U ≥ 0, ∃ L : ℝ≥0,
        (∀ p, ‖W p‖ ≤ U) ∧ (∀ p, ‖fderiv ℝ W p‖ ≤ L) ∧
        LipschitzWith L W ∧ ∀ t : ℝ, LipschitzWith L (fun x : Plane => W (t, x)) := by
  obtain ⟨P, G, hP, hG, hGS, hKG, hstream⟩ :=
    ClusterLocalStream.exists_cluster_stream hT hr hell hrl hb hsep hS hV hdiv hTube
  have hK := ClusterSupportTube.isCompact_tube (R := r) hT hb
  obtain ⟨Pe, N, hPe, hcPe, hPeG, hN, hKN, hNG, hEq, _⟩ :=
    CompactScalarRegularity.exists_extension hK hG hKG hP.contDiffOn
  let W := StreamTestDerivatives.streamTest Pe
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := StreamTestDerivatives.contDiff_streamTest hPe
  have hsupp : tsupport W ⊆ tsupport Pe :=
    StreamTestDerivatives.tsupport_streamTest_subset (hPe.differentiable (by simp))
  have hcW : HasCompactSupport W := hcPe.of_isClosed_subset (isClosed_tsupport W) hsupp
  have heq : EqOn W V N := by
    intro p hp
    have he : Pe =ᶠ[𝓝 p] P := by
      filter_upwards [hN.mem_nhds hp] with q hq
      exact hEq hq
    have heSlice : (fun z : Plane => Pe (p.1, z)) =ᶠ[𝓝 p.2] fun z => P (p.1, z) :=
      he.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
    change perp (gradient (fun z : Plane => Pe (p.1, z)) p.2) = V p
    rw [heSlice.gradient_eq]
    exact hstream p (hNG hp)
  have hjet : EqOn (fderiv ℝ W) (fderiv ℝ V) N := by
    intro p hp
    have he : W =ᶠ[𝓝 p] V := by
      filter_upwards [hN.mem_nhds hp] with q hq
      exact heq hq
    exact he.fderiv_eq
  refine ⟨Pe, W, N, hPe, hcPe, rfl, hW, hcW, hsupp,
    hPeG.trans hGS, hN, hKN, hNG.trans hGS, heq, hjet, ?_, global_bounds hW hcW⟩
  intro p
  exact ConvectionIntegration.trace_fderiv_streamTest
    (hPe.comp (contDiff_const.prodMk contDiff_id)) p.2

end EulerLean.Patch.CompactExteriorExtension
