import EulerLean.Euler.RealRieszSymmetry
import EulerLean.Euler.CanonicalDivWeakCurl
import EulerLean.Euler.L2DivCurlRigidity
import EulerLean.Euler.PrescribedPatchRelativePrimitive

/-!
# The actual normalized K-div adjoint on divergence-free L2 fields

Source PDF86–87, the relative-energy work before nonlinear integration
by parts. The ACTUAL RieszL2 matrix defines a bounded gradient operator.
Its symmetry follows from the already proved real Riesz self-adjointness
and the true mixed-index equality (proved by weak Poisson calibration and
weak harmonic L2 rigidity). Genuine finite L2 representatives identify
this matrix with -J*correction, retaining the physical 2*pi normalization.
No projection, matrix formula or adjoint identity is assumed.

For an actual weak-divergence-free L2 field w, the proved correction div
and curl tests and actual L2 div-curl rigidity give correction(Jw)=-w.
The symmetric gradient operator therefore fixes Jw. Actual real Hilbert
pairing then yields <w,correction(F)>=-<Jw,F> for EVERY genuine L2 F.
The final relative-canonical corollary DERIVES weak divergence from the
actual original canonical velocities. No spatial derivative is supplied.

For a real scalar zeta in L-infinity, true product L2 membership precedes
the additional exact cancellation <w,correction(zeta*w)>=0. This stronger
identity is compatible with the source's weaker order-zero work bound;
it assumes neither global curl-zero of the exterior nor individual
self-velocity L2. These are static analytic work identities, not an
energy inequality, Osgood argument or prescribed-patch uniqueness claim.
No private proof is ported and no rough pointwise K-div formula is claimed.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalDivAdjoint
open Set Filter MeasureTheory RieszGradientL2 CanonicalDivL2
open PrescribedPatchRelativePrimitive
open scoped ENNReal Topology

theorem riesz_swap (i j : Fin 2) (f : RealL2) : riesz i j f = riesz j i f := by
  apply Lp.ext
  apply WeakHarmonicL2.ae_eq_of_tested_laplacians_eq (Lp.memLp _) (Lp.memLp _)
  intro ψ hψ hc
  rw [(weak_poisson i j f hψ hc).2.2,(weak_poisson j i f hψ hc).2.2]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  exact (hψ.contDiffAt (x:=x)).isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2=2 by norm_num]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
      (SmoothCanonicalRieszL2.basis i) (SmoothCanonicalRieszL2.basis j)

def embed (i : Fin 2) : RealL2 →L[ℝ] VectorL2 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (SmoothCanonicalRieszL2.basis i)).compLpL 2 volume

theorem embed_ae (i : Fin 2) (f : RealL2) : (embed i f : Plane → Plane) =ᵐ[volume]
    fun x => f x • SmoothCanonicalRieszL2.basis i :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (SmoothCanonicalRieszL2.basis i)).coeFn_compLpL f

theorem inner_embed (i : Fin 2) (w : VectorL2) (f : RealL2) :
    inner ℝ w (embed i f) = inner ℝ (coordinate i w) f := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae i f,coeFn_coordinate i w] with x he hc
  rw [he,hc]
  fin_cases i <;> simp [coordinateDual,Complex.inner,Complex.real_smul]

theorem embed_inner (i : Fin 2) (f : RealL2) (w : VectorL2) :
    inner ℝ (embed i f) w = inner ℝ f (coordinate i w) := by
  rw [real_inner_comm,inner_embed,real_inner_comm]

def gradientProjection : VectorL2 →L[ℝ] VectorL2 :=
  -((embed 0).comp ((riesz 0 0).comp (coordinate 0)+(riesz 0 1).comp (coordinate 1))+
    (embed 1).comp ((riesz 1 0).comp (coordinate 0)+(riesz 1 1).comp (coordinate 1)))

theorem gradient_inner_symm (f g : VectorL2) :
    inner ℝ f (gradientProjection g) = inner ℝ (gradientProjection f) g := by
  simp only [gradientProjection,neg_apply,add_apply,
    ContinuousLinearMap.comp_apply,inner_neg_right,inner_add_right,inner_neg_left,inner_add_left,
    inner_embed,embed_inner]
  simp_rw [←RealRieszSymmetry.riesz_inner_symm]
  simp_rw [riesz_swap 0 1]
  ring

theorem gradientProjection_ae (f : VectorL2) : (gradientProjection f : Plane → Plane) =ᵐ[volume]
    fun x => -((riesz 0 0 (coordinate 0 f) x+riesz 0 1 (coordinate 1 f) x) • (1 : Plane)+
      (riesz 1 0 (coordinate 0 f) x+riesz 1 1 (coordinate 1 f) x) • Complex.I) := by
  let a := riesz 0 0 (coordinate 0 f)+riesz 0 1 (coordinate 1 f)
  let b := riesz 1 0 (coordinate 0 f)+riesz 1 1 (coordinate 1 f)
  filter_upwards [Lp.coeFn_neg (embed 0 a+embed 1 b),Lp.coeFn_add (embed 0 a) (embed 1 b),
    embed_ae 0 a,embed_ae 1 b,Lp.coeFn_add (riesz 0 0 (coordinate 0 f)) (riesz 0 1 (coordinate 1 f)),
    Lp.coeFn_add (riesz 1 0 (coordinate 0 f)) (riesz 1 1 (coordinate 1 f))] with x hn ha h0 h1 hsa hsb
  simp only [Pi.neg_apply,Pi.add_apply] at hn ha hsa hsb
  change (- (embed 0 a+embed 1 b) : VectorL2) x = _
  rw [hn,ha,h0,h1]
  simp only [SmoothCanonicalRieszL2.basis_zero,SmoothCanonicalRieszL2.basis_one]
  change -(a x • (1 : Plane)+b x • Complex.I) = _
  rw [show a x = _ from hsa,show b x = _ from hsb]

theorem gradient_eq_neg_rotate_correction (f : VectorL2) :
    gradientProjection f = -CanonicalDivWeakCurl.rotate (correction f) := by
  apply Lp.ext
  filter_upwards [gradientProjection_ae f,Lp.coeFn_neg (CanonicalDivWeakCurl.rotate (correction f)),
    CanonicalDivWeakCurl.rotate_ae (correction f),coeFn_correction f,
    coeFn_operator (coordinate 0 f),coeFn_operator (coordinate 1 f)] with x hp hn hr hc hd0 hd1
  simp only [Pi.neg_apply] at hn
  rw [hp,hn,hr,hc,hd0,hd1]
  have hs0 := congrArg (fun g : RealL2 => g x) (riesz_swap 0 1 (coordinate 0 f))
  have hs1 := congrArg (fun g : RealL2 => g x) (riesz_swap 0 1 (coordinate 1 f))
  apply Complex.ext <;>
    simp [pointwise,rankMap,coordinateDual,perp,Complex.real_smul]
  all_goals
    first | rw [hs0] | rw [hs1]
    field_simp <;> ring

theorem rotate_sq (f : VectorL2) : CanonicalDivWeakCurl.rotate (CanonicalDivWeakCurl.rotate f) = -f := by
  apply Lp.ext
  filter_upwards [CanonicalDivWeakCurl.rotate_ae (CanonicalDivWeakCurl.rotate f),
    CanonicalDivWeakCurl.rotate_ae f,Lp.coeFn_neg f] with x h1 h2 hn
  simp only [Pi.neg_apply] at hn
  rw [h1,h2,hn]
  simp [perp,←mul_assoc]

theorem rotate_inner_skew (f g : VectorL2) :
    inner ℝ f (CanonicalDivWeakCurl.rotate g) = -inner ℝ (CanonicalDivWeakCurl.rotate f) g := by
  rw [L2.inner_def,L2.inner_def,←integral_neg]
  apply integral_congr_ae
  filter_upwards [CanonicalDivWeakCurl.rotate_ae f,CanonicalDivWeakCurl.rotate_ae g] with x hf hg
  rw [hf,hg]
  simp [Complex.inner,perp_re,perp_im]

theorem correction_eq_rotate_gradient (f : VectorL2) :
    correction f = CanonicalDivWeakCurl.rotate (gradientProjection f) := by
  rw [gradient_eq_neg_rotate_correction,map_neg,rotate_sq,neg_neg]

theorem correction_rotate_of_div_zero (w : VectorL2)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (w x))=0) :
    correction (CanonicalDivWeakCurl.rotate w) = -w := by
  apply class_ext
  · intro ψ hψ hc
    have hd : divTest hψ hc w=0 := by rw [divTest_integral]; exact hdiv ψ hψ hc
    rw [(correction_tests hψ hc (CanonicalDivWeakCurl.rotate w)).1,map_neg,hd,neg_zero]
  · intro ψ hψ hc
    rw [(correction_tests hψ hc (CanonicalDivWeakCurl.rotate w)).2,map_neg]
    rfl

theorem gradient_rotate_of_div_zero (w : VectorL2)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (w x))=0) :
    gradientProjection (CanonicalDivWeakCurl.rotate w) = CanonicalDivWeakCurl.rotate w := by
  rw [gradient_eq_neg_rotate_correction,correction_rotate_of_div_zero w hdiv,map_neg,neg_neg]

theorem correction_inner_of_div_zero (w F : VectorL2)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (w x))=0) :
    inner ℝ w (correction F) = -inner ℝ (CanonicalDivWeakCurl.rotate w) F := by
  rw [correction_eq_rotate_gradient,rotate_inner_skew,gradient_inner_symm,
    gradient_rotate_of_div_zero w hdiv]

theorem weighted_correction_work_zero (w : VectorL2) {ζ : Plane → ℝ} (hζ : MemLp ζ ⊤ volume)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (w x))=0) :
    inner ℝ w (weightedCorrection hζ (Lp.memLp w))=0 := by
  rw [weightedCorrection,CanonicalDivL2.applyFunction,correction_inner_of_div_zero _ _ hdiv]
  apply neg_eq_zero.mpr
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  have hF : MemLp (ζ • (w : Plane → Plane)) 2 volume := (Lp.memLp w).smul hζ
  filter_upwards [CanonicalDivWeakCurl.rotate_ae w,hF.coeFn_toLp] with x hr hF
  rw [hr,hF]
  simp [Complex.inner,perp_re,perp_im,Complex.real_smul,Pi.smul_apply']
  ring

theorem relative_correction_inner {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hw : MemLp (fun x => canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume)
    (F : VectorL2) :
    inner ℝ (hw.toLp _) (correction F) = -inner ℝ (CanonicalDivWeakCurl.rotate (hw.toLp _)) F := by
  apply correction_inner_of_div_zero
  intro ψ hψ hc
  rw [←divTest_integral hψ hc]
  exact (relative_tests h₁1 h₁T h₂1 h₂T hw hψ hc).1

end EulerLean.Euler.CanonicalDivAdjoint
