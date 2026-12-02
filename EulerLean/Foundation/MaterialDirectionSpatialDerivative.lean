import EulerLean.Foundation.PlanarTimeSpaceDerivative

/-!
# Actual spatial differentiation in a frozen material direction

Apply the proved generic planar reverse mixed derivative to the TRUE
linear shear (t,y) -> (t,y+t*v). Its actual spatial derivative is the
original spatial derivative after a genuine translation, unconditionally.
The actual chain rule identifies the time partial of this pulled-back
field with the ORIGINAL joint derivative in direction (1,v).

Consequently C1 of the original field and its ACTUAL spatial derivative
suffices; no second pure time derivative, joint C2, assigned material jet
or spatially varying direction is assumed. The queried v stays fixed
before every spatial differentiation. Source PDF pp.30--32 and77--78,
the first-time/spatial commutation for actual material-stream Hessians.
-/

noncomputable section
namespace EulerLean.MaterialDirectionSpatialDerivative
open Set Filter
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hasFDerivAt_material {S : Set (ℝ × ℂ)} (hS : IsOpen S) {G : ℝ × ℂ → F}
    (hG : ContDiffOn ℝ 1 G S)
    (hD : ContDiffOn ℝ 1 (fun p : ℝ × ℂ => fderiv ℝ (fun x => G (p.1,x)) p.2) S)
    {p : ℝ × ℂ} (hp : p ∈ S) (v : ℂ) :
    HasFDerivAt (fun x : ℂ => fderiv ℝ G (p.1,x) (1,v))
      (fderiv ℝ (fun q : ℝ × ℂ => fderiv ℝ (fun x => G (q.1,x)) q.2) p (1,v)) p.2 := by
  let A : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℂ)+(ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight v)
  have hA (q : ℝ × ℂ) : A q=(q.1,q.2+q.1 • v) := rfl
  have hAunit : A (1,0)=(1,v) := by rw [hA];simp only [one_smul,zero_add]
  let U := A ⁻¹' S
  let H := G ∘ A
  let D (q : ℝ × ℂ) := fderiv ℝ (fun x => G (q.1,x)) q.2
  let q : ℝ × ℂ := (p.1,p.2-p.1 • v)
  have hAq : A q=p := by
    rw [hA]
    dsimp only [q]
    simp only [sub_add_cancel,Prod.mk.eta]
  have hq : q ∈ U := by change A q ∈ S; simpa only [hAq] using hp
  have hU : IsOpen U := hS.preimage A.continuous
  have hH : ContDiffOn ℝ 1 H U := hG.comp A.contDiff.contDiffOn (fun _ h => h)
  have hDEq : (fun z : ℝ × ℂ => fderiv ℝ (fun x => H (z.1,x)) z.2)=D ∘ A := by
    funext z
    change fderiv ℝ (fun x => G (z.1,x+z.1 • v)) z.2=
      fderiv ℝ (fun x => G (z.1,x)) (z.2+z.1 • v)
    exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun x : ℂ => G (z.1,x)) (x := z.2) (z.1 • v)
  have hDH : ContDiffOn ℝ 1 (fun z : ℝ × ℂ => fderiv ℝ (fun x => H (z.1,x)) z.2) U := by
    rw [hDEq]
    exact hD.comp A.contDiff.contDiffOn (fun _ h => h)
  have hHD := PlanarTimeSpaceDerivative.hasFDerivAt_timePartial hU hH hDH hq
  have hDD : HasFDerivAt (D ∘ A) ((fderiv ℝ D (A q)).comp A) q :=
    ((hD.contDiffAt (hS.mem_nhds (show A q ∈ S from hq))).differentiableAt
      (by norm_num)).hasFDerivAt.comp q A.hasFDerivAt
  have hDHD : HasFDerivAt (fun z : ℝ × ℂ => fderiv ℝ (fun x => H (z.1,x)) z.2)
      ((fderiv ℝ D (A q)).comp A) q := by rw [hDEq];exact hDD
  rw [hDHD.fderiv,ContinuousLinearMap.comp_apply,hAunit,hAq] at hHD
  have hTime (y : ℂ) (hy : (p.1,y) ∈ S) :
      LocalTimeSpaceDerivative.timePartial H (p.1,y-p.1 • v)=fderiv ℝ G (p.1,y) (1,v) := by
    have ha : A (p.1,y-p.1 • v)=(p.1,y) := by rw [hA];simp only [sub_add_cancel]
    have hd := ((hG.contDiffAt (hS.mem_nhds (show A (p.1,y-p.1 • v) ∈ S from ha.symm ▸ hy))).differentiableAt
      (by norm_num)).hasFDerivAt.comp (p.1,y-p.1 • v) A.hasFDerivAt
    change (fderiv ℝ (G ∘ A) (p.1,y-p.1 • v)) (1,0)=_
    rw [hd.fderiv,ContinuousLinearMap.comp_apply,hAunit,ha]
  have hComp := hHD.comp p.2 ((hasFDerivAt_id p.2).sub_const (p.1 • v))
  apply (show HasFDerivAt (fun x : ℂ => LocalTimeSpaceDerivative.timePartial H (p.1,x-p.1 • v))
      (fderiv ℝ D p (1,v)) p.2 from by
        simpa only [q,Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using! hComp).congr_of_eventuallyEq
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (hS.mem_nhds hp)] with y hy
  exact (hTime y hy).symm

end EulerLean.MaterialDirectionSpatialDerivative
