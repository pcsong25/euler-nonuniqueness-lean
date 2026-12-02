import EulerLean.Foundation.SpatialJetMaterialDerivative
import EulerLean.Foundation.DirectionalSpatialDerivative

/-!
# Actual spatial jets of the ORIGINAL material Jacobian

For source PDF pp.30--32, (4.5), the original joint Jacobian in direction
(1,v) splits into its true time partial plus the true spatial differential.
Every spatial derivative commutes with that material direction, with v
held constant in SPACE. The first-time commutation is proved by actual
FTC on a common cylinder; spatial direction commutation uses actual
smoothness and real second-derivative symmetry, localized to the genuine
open spatial fibre. All derivative identities concern the original G.

Callers must derive actual spatial smoothness and joint spatial-jet C0
of G and its ORIGINAL time partial. No mixed/time jet, rate-time derivative,
endpoint derivative, PDE estimate or joint time-infinity is supplied.
The conclusion is actual jet C1 and exact material-jet identity, allowing
a locally proved original material-integral formula to be differentiated.
-/

noncomputable section
namespace EulerLean.MaterialJacobianSpatialJet
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem material_split {G : ℝ × E → F} {p : ℝ × E}
    (hG : DifferentiableAt ℝ G p) (v : E) :
    fderiv ℝ G p (1,v)=LocalTimeSpaceDerivative.timePartial G p +
      fderiv ℝ (fun x => G (p.1,x)) p.2 v := by
  have hSlice := hG.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have hEq : fderiv ℝ (fun x => G (p.1,x)) p.2 v=fderiv ℝ G p (0,v) := by
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      zero_apply,ContinuousLinearMap.id_apply] using
      congrArg (fun D : E →L[ℝ] F => D v) hSlice.fderiv
  rw [hEq,LocalTimeSpaceDerivative.timePartial,←map_add]
  congr 1
  simp

open Set Filter
open scoped Topology

theorem c1_material [CompleteSpace F] {S : Set (ℝ × E)} (hS : IsOpen S)
    {G : ℝ × E → F} (hG : ContDiffOn ℝ 1 G S)
    (hSpace : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (t,x)) ((Prod.mk t) ⁻¹' S))
    (hRate : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => LocalTimeSpaceDerivative.timePartial G (t,x)) ((Prod.mk t) ⁻¹' S))
    (hGC : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2) S)
    (hRC : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m
        (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) p.2) S) (m : ℕ) :
    ContDiffOn ℝ 1 (fun p : ℝ × E => iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2) S ∧
      ∀ p ∈ S, ∀ v : E,
        fderiv ℝ (fun q : ℝ × E => iteratedFDeriv ℝ m (fun x => G (q.1,x)) q.2) p (1,v)=
          iteratedFDeriv ℝ m (fun x => fderiv ℝ G (p.1,x) (1,v)) p.2 := by
  obtain ⟨hC1,hJac⟩ := SpatialJetMaterialDerivative.c1_material hS hG hSpace hRate hGC hRC m
  refine ⟨hC1,?_⟩
  intro p hp v
  let U := (Prod.mk p.1) ⁻¹' S
  have hU : IsOpen U := hS.preimage (continuous_const.prodMk continuous_id)
  have hEq : (fun x => fderiv ℝ G (p.1,x) (1,v)) =ᶠ[𝓝 p.2]
      (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)+
        fderiv ℝ (fun z => G (p.1,z)) x v) := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact material_split ((hG.contDiffAt (hS.mem_nhds hx)).differentiableAt (by norm_num)) v
  have hSmooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => fderiv ℝ (fun z => G (p.1,z)) x v) p.2 :=
    (((hSpace p.1).contDiffAt (hU.mem_nhds hp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hm : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)
  have hRateEq := ((hEq.iteratedFDeriv ℝ m).eq_of_nhds).trans
    (fun_iteratedFDeriv_add_apply (((hRate p.1).contDiffAt (hU.mem_nhds hp)).of_le hm) (hSmooth.of_le hm))
  rw [hJac p hp v,hRateEq,
    DirectionalSpatialDerivative.iteratedFDeriv_direction hU (hSpace p.1) hp v m]
end EulerLean.MaterialJacobianSpatialJet
