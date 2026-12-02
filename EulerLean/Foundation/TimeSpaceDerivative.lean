/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team

The private compact-time integral helper follows the primary dominated
parameter-integral argument also present in the read-only LeanPDE lemma
`PDE.Analysis.hasFDerivAt_intervalIntegral_of_continuousOn`, in
`PDE/Analysis/Integration/ParametricIntervalSmooth/Local.lean` at the pinned
revision 188c7213dc6d05ac2eb37bfaa612fac638d51d4e.
Original file SHA256: 78165bcf84637773204e8e2d94077d493c8bc97eec506b6ca5737690dad4a9cf.
The existing isolated CompactFamilyBound import supplies the local
compact-family bound. No new private import or original-file edit occurs.
The time/space commutation argument below is new.
-/

import EulerLean.Imported.LeanPDE.CompactFamilyBound
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One time derivative commutes with an actual spatial derivative

For a Banach-valued field on an open time/space cylinder, the actual
pointwise time derivative is R. Joint continuity of R and its actual
spatial derivative, together with spatial differentiability, suffices to
identify the time derivative of the actual spatial derivative of the
original field. No time derivative of R or joint C2 hypothesis is used.

The proof first obtains the original time-increment identity on a compact
INTERIOR interval. Compact-family domination permits spatial
differentiation of that genuine integral. A second genuine FTC then gives
the EVERY-interior-time derivative of the original spatial derivative.
No endpoint derivative, AE-to-C1 upgrade, higher mixed jet, PDE identity,
all-order material estimate or joint time-infinity claim is made.

This is a calculus prerequisite for the material-spatial commutation in
source PDF pp.30--32, equation (4.5). Its first-time and spatial derivative
hypotheses must be derived from the actual source field by callers.
-/

noncomputable section
namespace EulerLean.TimeSpaceDerivative
open Set Filter MeasureTheory
open scoped Topology Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity on a compact time strip supplies genuine local domination. -/
private theorem integral_hasFDerivAt {U : Set E} (hU : IsOpen U)
    {R : ℝ → E → F} {a b : ℝ}
    (hR : ContinuousOn (fun p : E × ℝ => R p.2 p.1) (U ×ˢ uIcc a b))
    (hD : ContinuousOn (fun p : E × ℝ => fderiv ℝ (R p.2) p.1) (U ×ˢ uIcc a b))
    (hd : ∀ s ∈ uIcc a b, ∀ y ∈ U, DifferentiableAt ℝ (R s) y)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ s in a..b, R s y) (∫ s in a..b, fderiv ℝ (R s) x) x := by
  have hslice (y : E) (hy : y ∈ U) : ContinuousOn (fun s => R s y) (uIcc a b) :=
    hR.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hy,hs⟩)
  have hsliceD : ContinuousOn (fun s => fderiv ℝ (R s) x) (uIcc a b) :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hx,hs⟩)
  obtain ⟨V,hV,C,hVU,hC⟩ := hD.exists_bound_nhds_of_isCompact hU isCompact_uIcc hx
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := V) (bound := fun _ => C) hV
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hslice y hy).intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  · exact (hslice x hx).intervalIntegrable
  · exact hsliceD.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  · exact Eventually.of_forall (fun s hs y hy => hC y hy s (uIoc_subset_uIcc hs))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun s hs y hy =>
      (hd s (uIoc_subset_uIcc hs) y (hVU hy)).hasFDerivAt)

/-- Mixed differentiation from a genuine first-time derivative, without a second time jet. -/
theorem hasDerivAt_fderiv {U : Set E} (hU : IsOpen U) {a b : ℝ}
    {f R : ℝ → E → F}
    (hR : ContinuousOn (fun p : ℝ × E => R p.1 p.2) (Ioo a b ×ˢ U))
    (hD : ContinuousOn (fun p : ℝ × E => fderiv ℝ (R p.1) p.2) (Ioo a b ×ˢ U))
    (hTime : ∀ s ∈ Ioo a b, ∀ y ∈ U, HasDerivAt (fun t => f t y) (R s y) s)
    (hSpace : ∀ s ∈ Ioo a b, ∀ y ∈ U, DifferentiableAt ℝ (f s) y)
    (hRSpace : ∀ s ∈ Ioo a b, ∀ y ∈ U, DifferentiableAt ℝ (R s) y)
    {t : ℝ} (ht : t ∈ Ioo a b) {x : E} (hx : x ∈ U) :
    HasDerivAt (fun s => fderiv ℝ (f s) x) (fderiv ℝ (R t) x) t := by
  let u := (a+t)/2
  let v := (t+b)/2
  have hut : u < t := by dsimp [u]; linarith [ht.1]
  have htv : t < v := by dsimp [v]; linarith [ht.2]
  have huv : u ≤ v := hut.le.trans htv.le
  have hInside : Icc u v ⊆ Ioo a b := by
    intro s hs
    dsimp [u,v] at hs
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have hu : u ∈ Ioo a b := hInside ⟨le_rfl,huv⟩
  have hIncrement (s : ℝ) (hs : s ∈ Icc u v) (y : E) (hy : y ∈ U) :
      f s y=f u y+∫ r in u..s, R r y := by
    have hRange : uIcc u s ⊆ Icc u v := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc le_rfl hs.2
    have hRC : ContinuousOn (fun r => R r y) (uIcc u s) :=
      hR.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hInside (hRange hr),hy⟩)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hTime r (hInside (hRange hr)) y hy) hRC.intervalIntegrable
    exact (sub_eq_iff_eq_add.mp hI.symm).trans (add_comm _ _)
  have hSpatial (s : ℝ) (hs : s ∈ Icc u v) :
      fderiv ℝ (f s) x=fderiv ℝ (f u) x+∫ r in u..s, fderiv ℝ (R r) x := by
    have hRange : uIcc u s ⊆ Icc u v := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc le_rfl hs.2
    have hRC : ContinuousOn (fun p : E × ℝ => R p.2 p.1) (U ×ˢ uIcc u s) :=
      hR.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun p hp => ⟨hInside (hRange hp.2),hp.1⟩)
    have hDC : ContinuousOn (fun p : E × ℝ => fderiv ℝ (R p.2) p.1) (U ×ˢ uIcc u s) :=
      hD.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun p hp => ⟨hInside (hRange hp.2),hp.1⟩)
    have hInt := integral_hasFDerivAt hU hRC hDC
      (fun r hr y hy => hRSpace r (hInside (hRange hr)) y hy) hx
    have hAdd := ((hSpace u hu x hx).hasFDerivAt.add hInt).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hIncrement s hs y hy)
    exact hAdd.fderiv
  have hDC : ContinuousOn (fun s => fderiv ℝ (R s) x) (Icc u v) :=
    hD.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hInside hs,hx⟩)
  have hDI : IntervalIntegrable (fun s => fderiv ℝ (R s) x) volume u t := by
    apply ContinuousOn.intervalIntegrable
    exact hDC.mono (by rw [uIcc_of_le hut.le]; exact Icc_subset_Icc le_rfl htv.le)
  have hNear : Icc u v ∈ 𝓝 t := Icc_mem_nhds hut htv
  have hFTC := intervalIntegral.integral_hasDerivAt_right hDI
    (⟨Icc u v,hNear,hDC.aestronglyMeasurable measurableSet_Icc⟩)
      (hDC.continuousAt hNear)
  exact (hFTC.const_add (fderiv ℝ (f u) x)).congr_of_eventuallyEq
    (by
      filter_upwards [hNear] with s hs
      exact hSpatial s hs)

end EulerLean.TimeSpaceDerivative
