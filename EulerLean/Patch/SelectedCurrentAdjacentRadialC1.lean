import EulerLean.Patch.SelectedCurrentAdjacentLineC1

/-! Actual radial consumer, source printed56.
The ENTIRE current adjacent packet is retained first. Its genuine macro-half
bound supplies nonvanishing independently of its unchanged CLOCK implication.
Only the already-proved public inverse-four calculus is used; the original
physical-zero anchor, preentry age and native rate remain literal.
No duration, deadline, forcing payment, stop removal or Main claim follows.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedCurrentAdjacentRadialHelper
open Set MeasureTheory Euler TransportMoment
open SelectedCurrentAdjacentLineHelper HierarchyAdjacentMeanNormalizedLineC1

/-- OUTPUT only: the ENTIRE old current packet precedes all new radial rows. -/
def CurrentRadialData (q L δ ap T tin S:ℝ) (n N:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
  let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) (fun t=>canonicalVelocity (Ω t)) t
  let g:=fun t=>c n t-c (n+1) t
  let gr:=fun t=>r n t-r (n+1) t
  let gap:=Scales.R L n-Scales.R L (n+1)
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let z:=fun s=>gap⁻¹ • g (tin+τ*s)
  let zr:=fun s=>(τ/gap) • gr (tin+τ*s)
  let Cline:=2*(256/(ap/2)^2+8/(ap/2))+272
  let Cz:=2*Cline
  let A:=τ*Scales.h L^Scales.beta q+Scales.positionRatio q L n
  let Dact:=fun s=>‖g (tin+τ*s)‖/Scales.d q L n
  CurrentAdjacentData q L δ ap T tin S n N Ω μ ∧
  (∀s∈Icc (-s0) S,
    0<Dact s ∧ (Scales.D q L n/Dact s)^4=‖z s‖^(-4:ℤ) ∧
    |‖z s‖^(-4:ℤ)-1|≤128*‖z s-1‖ ∧
    |‖z s‖^(-4:ℤ)-1|≤384*δ ∧
    |‖z s‖^(-4:ℤ)-1|≤128*Cz*(s0+s)*A) ∧
  ∀s∈Ioo (-s0) S,
    HasDerivAt (fun v=>‖z v‖^(-4:ℤ)) (-4*inner ℝ (z s) (zr s)/‖z s‖^6) s ∧
    ‖-4*inner ℝ (z s) (zr s)/‖z s‖^6‖≤128*‖zr s‖ ∧
    ‖-4*inner ℝ (z s) (zr s)/‖z s‖^6‖≤128*Cz*A

theorem current_radial_at {q L δ ap T tin S:ℝ} {n N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hData:CurrentAdjacentData q L δ ap T tin S n N Ω μ):
    CurrentRadialData q L δ ap T tin S n N Ω μ:=by
  let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
  let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) (fun t=>canonicalVelocity (Ω t)) t
  let g:=fun t=>c n t-c (n+1) t
  let gr:=fun t=>r n t-r (n+1) t
  let gap:=Scales.R L n-Scales.R L (n+1)
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let z:=fun s=>gap⁻¹ • g (tin+τ*s)
  let zr:=fun s=>(τ/gap) • gr (tin+τ*s)
  let Cline:=2*(256/(ap/2)^2+8/(ap/2))+272
  let Cz:=2*Cline
  let A:=τ*Scales.h L^Scales.beta q+Scales.positionRatio q L n
  let Dact:=fun s=>‖g (tin+τ*s)‖/Scales.d q L n
  have hN:NormalizedData q L tin S Cline n g gr:=hData.1
  have hGap:0<gap:=hN.1
  have hd:0<Scales.d q L n:=Scales.d_pos q L n
  have hHalf (s:ℝ) (hs:s∈Icc (-s0) S):1/2≤‖z s‖:=
    (hData.2.2.2 s hs).2
  have hValue (s:ℝ) (hs:s∈Icc (-s0) S):
      |‖z s‖^(-4:ℤ)-1|≤128*‖z s-1‖:=
    (inverse_four_difference (hHalf s hs)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [norm_one] using abs_norm_sub_norm_le (z s) (1:Plane))
        (by norm_num))
  have hClosed (s:ℝ) (hs:s∈Icc (-s0) S):
      0<Dact s ∧ (Scales.D q L n/Dact s)^4=‖z s‖^(-4:ℤ) ∧
      |‖z s‖^(-4:ℤ)-1|≤128*‖z s-1‖ ∧
      |‖z s‖^(-4:ℤ)-1|≤384*δ ∧
      |‖z s‖^(-4:ℤ)-1|≤128*Cz*(s0+s)*A:=by
    have hnz:0<‖z s‖:=lt_of_lt_of_le (by norm_num) (hHalf s hs)
    have hg:‖g (tin+τ*s)‖=gap*‖z s‖:=by
      dsimp only [z]
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hGap).le]
      field_simp
    have hRat:(Scales.D q L n/Dact s)^4=‖z s‖^(-4:ℤ):=by
      dsimp only [Scales.D,Dact]
      rw [hg]
      simp only [zpow_neg]
      field_simp
      rfl
    refine ⟨div_pos (by rw [hg];exact mul_pos hGap hnz) hd,hRat,hValue s hs,?_,?_⟩
    · calc
        _≤128*(3*δ):=(hValue s hs).trans
          (mul_le_mul_of_nonneg_left (hData.2.2.2 s hs).1 (by norm_num))
        _=384*δ:=by ring
    · calc
        _≤128*(Cz*(s0+s)*A):=(hValue s hs).trans
          (mul_le_mul_of_nonneg_left (hN.2.2.2.2.2.2.2.1 s hs) (by norm_num))
        _=128*Cz*(s0+s)*A:=by ring
  have hOpen (s:ℝ) (hs:s∈Ioo (-s0) S):
      HasDerivAt (fun v=>‖z v‖^(-4:ℤ)) (-4*inner ℝ (z s) (zr s)/‖z s‖^6) s ∧
      ‖-4*inner ℝ (z s) (zr s)/‖z s‖^6‖≤128*‖zr s‖ ∧
      ‖-4*inner ℝ (z s) (zr s)/‖z s‖^6‖≤128*Cz*A:=by
    have hJet:=hN.2.2.2.2.2.2.1 s hs
    have hInv:=inverse_four_jet hJet.1 (hHalf s (Ioo_subset_Icc_self hs))
    exact ⟨hInv.1,hInv.2,(hInv.2.trans
      (mul_le_mul_of_nonneg_left hJet.2 (by norm_num))).trans_eq (by ring)⟩
  exact ⟨hData,hClosed,hOpen⟩

end EulerLean.Patch.SelectedCurrentAdjacentRadialHelper
