import EulerLean.Foundation.LocalTimeSpaceDerivative
import EulerLean.Imported.LeanPDE.PartialRegularity

/-!
# Genuine joint material derivatives of every actual spatial jet

For source PDF pp.30--32, (4.5), derive the genuine first-time
partial from the ORIGINAL joint C1 field, commute it with every
actual spatial derivative on one common local cylinder, and combine
with the true spatial differential using pinned partial calculus.

Actual slice smoothness and joint continuity of the spatial derivatives
of the original field and its actual first-time partial are explicit
calculus inputs. Source producers must derive them from actual integrals.
No desired mixed jet, derivative of the time rate, endpoint jet or joint
time C-infinity is assumed. The material direction is constant in SPACE.
-/

noncomputable section
namespace EulerLean.SpatialJetMaterialDerivative
open Set
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem c1_material {S : Set (ℝ × E)} (hS : IsOpen S)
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
          iteratedFDeriv ℝ m (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) p.2 +
            fderiv ℝ (iteratedFDeriv ℝ m (fun x => G (p.1,x))) p.2 v := by
  let H (p : ℝ × E) := iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2
  let R (p : ℝ × E) := iteratedFDeriv ℝ m
    (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) p.2
  let D (p : ℝ × E) := fderiv ℝ (iteratedFDeriv ℝ m (fun x => G (p.1,x))) p.2
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F
  have hDC : ContinuousOn D S := by
    simpa only [D,fderiv_iteratedFDeriv,Function.comp_apply,C] using!
      C.toContinuousLinearEquiv.toContinuousLinearMap.continuous.comp_continuousOn (hGC (m+1))
  have hTC : ContinuousOn (fun p => ContinuousLinearMap.toSpanSingleton ℝ (R p)) S :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ (E [×m]→L[ℝ] F)).continuous.comp_continuousOn (hRC m)
  have hTime (p : ℝ × E) (hp : p ∈ S) : HasFDerivAt
      (fun t => H (t,p.2)) (ContinuousLinearMap.toSpanSingleton ℝ (R p)) p.1 :=
    (LocalTimeSpaceDerivative.hasDerivAt_iteratedFDeriv hS hG hSpace hRate hRC hp m).hasFDerivAt
  have hSp (p : ℝ × E) (hp : p ∈ S) : HasFDerivAt (fun x => H (p.1,x)) (D p) p.2 := by
    have hU : IsOpen ((Prod.mk p.1) ⁻¹' S) := hS.preimage (continuous_const.prodMk continuous_id)
    exact (((hSpace p.1).contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (show (m : ℕ∞) < ⊤ from WithTop.coe_lt_top m))).hasFDerivAt
  refine ⟨PDE.Analysis.contDiffOn_one_of_partial_derivatives hS hTC hDC hTime hSp,?_⟩
  intro p hp v
  have hd := PDE.Analysis.hasFDerivAt_of_partial_derivatives hS hTC hDC hTime hSp hp
  rw [hd.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  rfl
end EulerLean.SpatialJetMaterialDerivative
