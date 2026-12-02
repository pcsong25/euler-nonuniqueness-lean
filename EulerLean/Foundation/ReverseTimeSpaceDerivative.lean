import EulerLean.Foundation.TimeSpaceDerivative
import EulerLean.Foundation.LocalTimeSpaceDerivative

/-!
# Genuine reverse mixed differentiation without a second time jet

For an original C1 field on a real rectangle and its genuine spatial
first derivative g, C1 of g suffices to differentiate the original time
partial in space. Swap the two real variables and apply the already
kernel-proved compact-interior FTC/spatial-integral theorem. Fixed CLM
evaluation then recovers the literal ORIGINAL time partials by the
actual chain rule, before neighborhood congruence.

No pure second-time derivative, full joint C2 hypothesis, assigned mixed
jet, desired PDE identity or derivative of an unproved integral is used.
Source PDF pp.77--78: this is the real-coordinate calculus prerequisite
for the actual material-stream Hessian and its quadratic remainder.
-/

noncomputable section
namespace EulerLean.ReverseTimeSpaceDerivative
open Set Filter
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hasDerivAt_timePartial {a b c d : ℝ} {f g : ℝ × ℝ → F}
    (hf : ContDiffOn ℝ 1 f (Ioo a b ×ˢ Ioo c d))
    (hg : ContDiffOn ℝ 1 g (Ioo a b ×ˢ Ioo c d))
    (hx : ∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d,
      HasDerivAt (fun y => f (t,y)) (g (t,x)) x)
    {t x : ℝ} (ht : t ∈ Ioo a b) (hx0 : x ∈ Ioo c d) :
    HasDerivAt (fun y => LocalTimeSpaceDerivative.timePartial f (t,y))
      (LocalTimeSpaceDerivative.timePartial g (t,x)) x := by
  let J : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let R (s y : ℝ) := g (y,s)
  have ho : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  have hgd := hg.continuousOn_fderiv_of_isOpen ho (by norm_num)
  have hRFD (s : ℝ) (hs : s ∈ Ioo c d) (y : ℝ) (hy : y ∈ Ioo a b) :
      HasFDerivAt (R s) ((fderiv ℝ g (y,s)).comp J) y :=
    (((hg.contDiffAt (ho.mem_nhds ⟨hy,hs⟩)).differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)))
  have hSwap : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Ioo c d ×ˢ Ioo a b) (Ioo a b ×ˢ Ioo c d) := fun _ hp => ⟨hp.2,hp.1⟩
  have hRC : ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) (Ioo c d ×ˢ Ioo a b) :=
    hg.continuousOn.comp continuous_swap.continuousOn hSwap
  have hDC : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (R p.1) p.2) (Ioo c d ×ˢ Ioo a b) := by
    have hh := (hgd.comp continuous_swap.continuousOn hSwap).clm_comp
      (continuousOn_const (c := J))
    exact hh.congr (fun p hp => (hRFD p.1 hp.1 p.2 hp.2).fderiv)
  have hSpace (s : ℝ) (hs : s ∈ Ioo c d) (y : ℝ) (hy : y ∈ Ioo a b) :
      DifferentiableAt ℝ (fun z => f (z,s)) y :=
    (((hf.contDiffAt (ho.mem_nhds ⟨hy,hs⟩)).differentiableAt (by norm_num)).comp y
      (differentiableAt_id.prodMk (differentiableAt_const s)))
  have hd := TimeSpaceDerivative.hasDerivAt_fderiv (f := fun s y => f (y,s))
    (R := R) isOpen_Ioo hRC hDC (fun s hs y hy => hx y hy s hs) hSpace
    (fun s hs y hy => (hRFD s hs y hy).differentiableAt) hx0 ht
  have heval := (ContinuousLinearMap.apply ℝ F (1 : ℝ)).hasFDerivAt.comp_hasDerivAt x hd
  have hTime {q : ℝ × ℝ → F} (hq : ContDiffOn ℝ 1 q (Ioo a b ×ˢ Ioo c d))
      (y : ℝ) (hy : y ∈ Ioo c d) :
      (fderiv ℝ (fun z => q (z,y)) t) 1=LocalTimeSpaceDerivative.timePartial q (t,y) := by
    have hd := ((hq.contDiffAt (ho.mem_nhds ⟨ht,hy⟩)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    rw [fderiv_apply_one_eq_deriv]
    simpa only [LocalTimeSpaceDerivative.timePartial,Function.comp_def,id_eq] using! hd.deriv
  have heRate := hTime hg x hx0
  change HasDerivAt (fun y => (fderiv ℝ (fun z => f (z,y)) t) 1)
    ((fderiv ℝ (R x) t) 1) x at heval
  change (fderiv ℝ (R x) t) 1=LocalTimeSpaceDerivative.timePartial g (t,x) at heRate
  rw [heRate] at heval
  apply heval.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx0] with y hy
  exact (hTime hf y hy).symm

end EulerLean.ReverseTimeSpaceDerivative
