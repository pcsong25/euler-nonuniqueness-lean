import EulerLean.Foundation.ReverseTimeSpaceDerivative
import EulerLean.Imported.LeanPDE.PartialRegularity
import Mathlib.Analysis.Complex.Basic

/-!
# A genuine reverse time/space derivative on the real plane

Joint C1 of the original Banach-valued field and of its ACTUAL spatial
Frechet derivative gives the ACTUAL spatial derivative of the original
partial-time derivative. A true local rectangle in each real line frame
permits the proved real reverse-derivative theorem to apply. Actual chain
rules identify its time partials; no mixed jet is assigned.

Continuous real and imaginary partials reconstruct the planar Frechet
derivative through the pinned PartialRegularity theorem. The PRIMARY
Complex.equivRealProdCLM is used as a continuous linear equivalence, with
its actual norms; no isometry to the max-norm product is asserted.

This is the first mixed-derivative prerequisite for source (7.4)/(7.5),
PDF pp.76--77. No pure second time derivative, joint C2, time-infinity,
Euler field, stream identity or material derivative is assumed. The
conclusion is at interior points of the original open domain only.
-/

noncomputable section
namespace EulerLean.PlanarTimeSpaceDerivative
open Set Filter
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem hasDerivAt_line {S : Set (ℝ × ℂ)} (hS : IsOpen S)
    {Ψ : ℝ × ℂ → F} (hΨ : ContDiffOn ℝ 1 Ψ S)
    (hDx : ContDiffOn ℝ 1 (fun p : ℝ × ℂ => fderiv ℝ (fun x => Ψ (p.1,x)) p.2) S)
    (t : ℝ) (z v : ℂ) (a : ℝ) (hp : (t,z+a • v) ∈ S) :
    HasDerivAt (fun r : ℝ => LocalTimeSpaceDerivative.timePartial Ψ (t,z+r • v))
      ((fderiv ℝ (fun p : ℝ × ℂ => fderiv ℝ (fun x => Ψ (p.1,x)) p.2)
        (t,z+a • v) (1,0)) v) a := by
  let D (p : ℝ × ℂ) := fderiv ℝ (fun x => Ψ (p.1,x)) p.2
  let σ (p : ℝ × ℝ) := (p.1,z+p.2 • v)
  let f (p : ℝ × ℝ) := Ψ (σ p)
  let g (p : ℝ × ℝ) := D (σ p) v
  have hσ : ContDiff ℝ 1 σ := by fun_prop
  have ho : IsOpen (σ ⁻¹' S) := hS.preimage hσ.continuous
  obtain ⟨I,U,hI,hU,ht,ha,hIU⟩ := isOpen_prod_iff.mp ho t a hp
  obtain ⟨a₀,b₀,htab,hIab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds ht)
  obtain ⟨c₀,d₀,hacd,hUcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds ha)
  let Q := Ioo a₀ b₀ ×ˢ Ioo c₀ d₀
  have hQ : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hSub : MapsTo σ Q S := fun p hp => hIU ⟨hIab hp.1,hUcd hp.2⟩
  have hf : ContDiffOn ℝ 1 f Q := hΨ.comp hσ.contDiffOn hSub
  have hg : ContDiffOn ℝ 1 g Q :=
    (hDx.comp hσ.contDiffOn hSub).clm_apply contDiffOn_const
  have hSpace (s : ℝ) (hs : s ∈ Ioo a₀ b₀) (r : ℝ) (hr : r ∈ Ioo c₀ d₀) :
      HasDerivAt (fun y => f (s,y)) (g (s,r)) r := by
    have hpS := hSub (x := (s,r)) ⟨hs,hr⟩
    have hSlice : DifferentiableAt ℝ (fun x : ℂ => Ψ (s,x)) (z+r • v) :=
      ((hΨ.contDiffAt (hS.mem_nhds hpS)).differentiableAt (by norm_num)).comp (z+r • v)
        ((differentiableAt_const s).prodMk differentiableAt_id)
    have hh := hSlice.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const v).const_add z)
    simpa only [f,g,D,σ,Function.comp_def,id_eq,one_smul] using hh
  have hd := ReverseTimeSpaceDerivative.hasDerivAt_timePartial hf hg hSpace htab hacd
  have hTime (r : ℝ) (hr : r ∈ Ioo c₀ d₀) :
      LocalTimeSpaceDerivative.timePartial f (t,r)=
        LocalTimeSpaceDerivative.timePartial Ψ (t,z+r • v) := by
    have hq := (hf.contDiffAt (hQ.mem_nhds (show (t,r) ∈ Q from ⟨htab,hr⟩))).differentiableAt (by norm_num)
    have h1 := hq.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
    have h2 := ((hΨ.contDiffAt (hS.mem_nhds (hSub (x := (t,r)) ⟨htab,hr⟩))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (z+r • v)))
    change HasDerivAt (fun s => f (s,r)) (LocalTimeSpaceDerivative.timePartial f (t,r)) t at h1
    change HasDerivAt (fun s => f (s,r)) (LocalTimeSpaceDerivative.timePartial Ψ (t,z+r • v)) t at h2
    exact h1.unique h2
  have hgT := ((hg.contDiffAt (hQ.mem_nhds (show (t,a) ∈ Q from ⟨htab,hacd⟩))).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t a))
  have hDT := ((hDx.contDiffAt (hS.mem_nhds hp)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (z+a • v)))
  have hEval := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t hDT
  change HasDerivAt (fun s => g (s,a)) (LocalTimeSpaceDerivative.timePartial g (t,a)) t at hgT
  change HasDerivAt (fun s => g (s,a)) ((fderiv ℝ D (t,z+a • v) (1,0)) v) t at hEval
  rw [hgT.unique hEval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hacd] with r hr
  exact (hTime r hr).symm

theorem hasFDerivAt_timePartial {S : Set (ℝ × ℂ)} (hS : IsOpen S)
    {Ψ : ℝ × ℂ → F} (hΨ : ContDiffOn ℝ 1 Ψ S)
    (hDx : ContDiffOn ℝ 1 (fun p : ℝ × ℂ => fderiv ℝ (fun x => Ψ (p.1,x)) p.2) S)
    {p : ℝ × ℂ} (hp : p ∈ S) :
    HasFDerivAt (fun x : ℂ => LocalTimeSpaceDerivative.timePartial Ψ (p.1,x))
      (fderiv ℝ (fun q : ℝ × ℂ => fderiv ℝ (fun x => Ψ (q.1,x)) q.2) p (1,0)) p.2 := by
  let A (q : ℝ × ℂ) := fderiv ℝ
    (fun r : ℝ × ℂ => fderiv ℝ (fun x => Ψ (r.1,x)) r.2) q (1,0)
  let e := Complex.equivRealProdCLM
  let U := {q : ℝ × ℝ | (p.1,e.symm q) ∈ S}
  let f (q : ℝ × ℝ) := LocalTimeSpaceDerivative.timePartial Ψ (p.1,e.symm q)
  let D₁ (q : ℝ × ℝ) := (ContinuousLinearMap.toSpanSingleton ℝ (A (p.1,e.symm q) 1))
  let D₂ (q : ℝ × ℝ) := (ContinuousLinearMap.toSpanSingleton ℝ (A (p.1,e.symm q) Complex.I))
  have hMap : Continuous (fun q : ℝ × ℝ => (p.1,e.symm q)) := continuous_const.prodMk e.symm.continuous
  have hU : IsOpen U := hS.preimage hMap
  have hA : ContinuousOn A S :=
    (hDx.continuousOn_fderiv_of_isOpen hS (by norm_num)).clm_apply continuousOn_const
  have hAC : ContinuousOn (fun q : ℝ × ℝ => A (p.1,e.symm q)) U :=
    hA.comp hMap.continuousOn (fun _ h => h)
  have hC₁ : ContinuousOn D₁ U :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ F).continuous.comp_continuousOn
      (hAC.clm_apply continuousOn_const)
  have hC₂ : ContinuousOn D₂ U :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ F).continuous.comp_continuousOn
      (hAC.clm_apply continuousOn_const)
  have h₁ (q : ℝ × ℝ) (hq : q ∈ U) :
      HasFDerivAt (fun x => f (x,q.2)) (D₁ q) q.1 := by
    change (p.1,e.symm q) ∈ S at hq
    have hh := hasDerivAt_line hS hΨ hDx p.1 (q.2 • Complex.I) 1 q.1 (by
      simpa only [U,e,Complex.equivRealProdCLM_symm_apply,Complex.real_smul,
        mul_one,Complex.ofReal_one,add_comm] using hq)
    convert! hh.hasFDerivAt using 1 <;>
      simp [f,D₁,A,e,Complex.equivRealProdCLM_symm_apply,Complex.real_smul,add_comm]
  have h₂ (q : ℝ × ℝ) (hq : q ∈ U) :
      HasFDerivAt (fun y => f (q.1,y)) (D₂ q) q.2 := by
    change (p.1,e.symm q) ∈ S at hq
    have hh := hasDerivAt_line hS hΨ hDx p.1 (q.1 : ℂ) Complex.I q.2 (by
      simpa only [U,e,Complex.equivRealProdCLM_symm_apply,Complex.real_smul] using hq)
    convert! hh.hasFDerivAt using 1 <;>
      simp [f,D₂,A,e,Complex.equivRealProdCLM_symm_apply,Complex.real_smul]
  have hq : e p.2 ∈ U := by
    change (p.1,e.symm (e p.2)) ∈ S
    simpa only [e.symm_apply_apply] using hp
  have hCoord := PDE.Analysis.hasFDerivAt_of_partial_derivatives hU hC₁ hC₂ h₁ h₂ hq
  have hBack := hCoord.comp p.2 e.hasFDerivAt
  convert! hBack using 1
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply,add_apply,D₁,D₂,
      ContinuousLinearMap.toSpanSingleton_apply,
      e,Complex.equivRealProdCLM_apply]
  change (A p) z=z.re • (A p) 1+z.im • (A p) Complex.I
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  simp only [Complex.real_smul,mul_one]
  exact (Complex.re_add_im z).symm

end EulerLean.PlanarTimeSpaceDerivative
