/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Minimal pinned coordinate derivatives for the weak-Poisson port

Read-only LeanPDE revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`.
Original files and full SHA256:
* `PDE/FDeriv/PartialDeriv.lean`:
  `0e0fc407311df987f7cab04d7b8b2517248e40117d3fa9ba477e4fb8b0db9dab`;
* `PDE/FDeriv/PartialDeriv/Support/Iterated.lean`:
  `fbece0f3ce00af05914e7f9bf47f0d49f2e97065854c23d23495b5dacaf3d231`;
* `PDE/FDeriv/Operators.lean`:
  `6922594f4d9924819623ccecb5dff640fa67687cd08f224f5fa4251eea128464`.

The original definitions of partialDeriv, iteratedPartialDeriv and laplacian
and the iterated-support proof are retained. Private `ℝ^n` notation is
expanded to real EuclideanSpace; module/public/expose and notation-dispatch
infrastructure are omitted. Smoothness is proved directly with primary
mathlib fderiv calculus instead of porting the notation-dispatch lemma.
All retained types have the same mathematical parameters and expressions.
The Apache-2.0 header is preserved; full license:
`LICENSES/LeanPDE-Apache-2.0.txt`.

These are actual coordinate derivatives built from fderiv. They are total
expressions; the weak-Poisson application always supplies actual C∞ regularity.
No Sobolev/weak-derivative predicate or mathematical postulate is introduced.
-/

noncomputable section

local notation:max "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def PDE.partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (f : ℝ^n → E) (x : ℝ^n) : E :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

namespace PDE

def iteratedPartialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (indices : List (Fin n)) (f : ℝ^n → E) (x : ℝ^n) : E :=
  match indices with
  | [] => f x
  | i :: rest => partialDeriv (n := n) i (fun y ↦ iteratedPartialDeriv rest f y) x

def laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ^n → E) (x : ℝ^n) : E :=
  ∑ i : Fin n, partialDeriv (n := n) i (fun y ↦ partialDeriv (n := n) i f y) x

theorem contDiff_top_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Fin n} {f : ℝ^n → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ partialDeriv i f x) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_top_iteratedPartialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ^n → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (indices : List (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedPartialDeriv indices f x) := by
  induction indices with
  | nil => simpa [iteratedPartialDeriv] using hf
  | cons i rest ih => simpa [iteratedPartialDeriv] using contDiff_top_partialDeriv (i := i) ih

theorem tsupport_iteratedPartialDeriv_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : List (Fin n)) (f : ℝ^n → E) :
    tsupport (iteratedPartialDeriv α f) ⊆ tsupport f := by
  induction α with
  | nil => exact Set.Subset.rfl
  | cons i α ih =>
    exact (tsupport_fderiv_apply_subset ℝ
      (f := iteratedPartialDeriv α f) (EuclideanSpace.single i 1)).trans ih

end PDE

theorem HasCompactSupport.iteratedPartialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ^n → E} (hf : HasCompactSupport f) (α : List (Fin n)) :
    HasCompactSupport (PDE.iteratedPartialDeriv α f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (PDE.tsupport_iteratedPartialDeriv_subset α f)
