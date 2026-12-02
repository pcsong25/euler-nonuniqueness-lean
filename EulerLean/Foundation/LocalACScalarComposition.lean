/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.IntegratedGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Local C1 scalar tests along actual AC curves

Compatible adaptation of the proved private-library theorem
PDE.Analysis.Evolution.AbsolutelyContinuousOnInterval.comp_contDiffOn,
PDE/Analysis/Evolution/Time/LocalChainRule.lean, pinned revision
188c7213dc6d05ac2eb37bfaa612fac638d51d4e (Apache2.0).
That source uses Lean4.35; this project keeps its locked Lean4.33/mathlib.
No private import or private-library edit is used.

The actual compact trajectory image turns genuine local C1 Lipschitz
bounds into ONE Lipschitz bound. The existing proved epsilon-delta AC
composition lemma then gives genuine AC of the same scalar/curve.
No global test regularity, finite-dimensionality, derivative bound,
assigned jet or composition-AC certificate is supplied.
-/

noncomputable section
namespace EulerLean.LocalACScalarComposition
open Set Filter
open scoped Topology

theorem comp_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {a b : ℝ} {φ : E → ℝ} {U : Set E}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 1 φ U) (himage : MapsTo γ (uIcc a b) U) :
    AbsolutelyContinuousOnInterval (φ ∘ γ) a b := by
  let S := γ '' uIcc a b
  have hS : IsCompact S := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hlocal : LocallyLipschitzOn S φ := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨K, V, hV, hK⟩ :=
      (hφ.contDiffAt (hU.mem_nhds (himage ht))).exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hlocal
  change AbsolutelyContinuousOnInterval (fun t => φ (γ t)) a b
  exact IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn
    (F := E) (f := γ) (g := φ) (A := S) (a := a) (b := b) (L := K) hγ hK
    (mapsTo_image γ (uIcc a b))

end EulerLean.LocalACScalarComposition
