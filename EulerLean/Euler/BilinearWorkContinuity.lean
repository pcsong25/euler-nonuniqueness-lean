import EulerLean.Euler.ClassicalRelativeWork

/-!
# Genuine cubic work continuity through Holder classes

Source PDF86–87, the spatial smoothing passage in the relative energy
identity. A genuine continuous bilinear map combines two actual Holder
classes into L2, then the true real Hilbert pairing with a third L2 class
is identified with the literal complete-target spatial integral.
All three memberships give genuine product integrability BEFORE that
representative identity. Only per-space AE representative equalities are
used; no pointwise equality of quotient representatives is inferred.

Strong convergence of the three actual finite-norm differences therefore
passes the work integrals to the limit. Either Holder exponent may be
infinity, provided its genuine strong convergence is proved separately.
This covers scalarL2 times vectorTop paired with vectorL2 and vectorTop
acted on by operatorL2 paired with vectorL2. No desired energy/work identity,
PDE, smooth approximation, or convergence of products is assumed.
The generic bilinear continuity lemma keeps primary complete normed-space
continuity separate from quotient-representative conversion.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.BilinearWorkContinuity

theorem bilinear_tendsto {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) {an : ℕ → A} {a : A} {bn : ℕ → B} {b : B}
    (ha : Filter.Tendsto an Filter.atTop (nhds a)) (hb : Filter.Tendsto bn Filter.atTop (nhds b)) :
    Filter.Tendsto (fun n=>L (an n) (bn n)) Filter.atTop (nhds (L a b)) :=
  (L.continuous₂.tendsto (a,b)).comp (ha.prodMk_nhds hb)

open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {p q : ℝ≥0∞} [Fact (1≤p)] [Fact (1≤q)] [ENNReal.HolderTriple p q 2]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Fact (1≤q)] [ENNReal.HolderTriple p q 2] in
theorem toLp_tendsto {fn : ℕ → Plane → E} {f : Plane → E}
    (hfn : ∀n,MemLp (fn n) p volume) (hf : MemLp f p volume)
    (hfconv : Tendsto (fun n=>(eLpNorm (fn n-f) p volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n=>(hfn n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [←MemLp.toLp_sub,Lp.norm_toLp] using hfconv

theorem integral_eq_inner (B : E →L[ℝ] F →L[ℝ] Plane)
    {f : Plane → E} {g : Plane → F} {w : Plane → Plane}
    (hf : MemLp f p volume) (hg : MemLp g q volume) (hw : MemLp w 2 volume) :
    Integrable (fun x=>inner ℝ (w x) (B (f x) (g x))) volume ∧
      (∫x,inner ℝ (w x) (B (f x) (g x)))=
        inner ℝ (hw.toLp w) (B.holderL volume p q 2 (hf.toLp f) (hg.toLp g)) := by
  let P := B.holderL volume p q 2 (hf.toLp f) (hg.toLp g)
  have hP : (P : Plane → Plane)=ᵐ[volume] (fun x=>B (f x) (g x)) := by
    have hh := B.coeFn_holder (r:=2) (hf.toLp f) (hg.toLp g)
    filter_upwards [hh,hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy hz
    rw [←hy,←hz]
    exact hx
  have he : (fun x=>inner ℝ ((hw.toLp w) x) (P x))=ᵐ[volume]
      (fun x=>inner ℝ (w x) (B (f x) (g x))) := by
    filter_upwards [hw.coeFn_toLp,hP] with x hx hy
    rw [hx,hy]
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) (hw.toLp w) P).congr he,?_⟩
  rw [L2.inner_def]
  exact (integral_congr_ae he).symm

theorem tendsto_integral (B : E →L[ℝ] F →L[ℝ] Plane)
    {fn : ℕ → Plane → E} {f : Plane → E} {gn : ℕ → Plane → F} {g : Plane → F}
    {wn : ℕ → Plane → Plane} {w : Plane → Plane}
    (hfn : ∀n,MemLp (fn n) p volume) (hf : MemLp f p volume)
    (hgn : ∀n,MemLp (gn n) q volume) (hg : MemLp g q volume)
    (hwn : ∀n,MemLp (wn n) 2 volume) (hw : MemLp w 2 volume)
    (hfconv : Tendsto (fun n=>(eLpNorm (fn n-f) p volume).toReal) atTop (𝓝 0))
    (hgconv : Tendsto (fun n=>(eLpNorm (gn n-g) q volume).toReal) atTop (𝓝 0))
    (hwconv : Tendsto (fun n=>(eLpNorm (wn n-w) 2 volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n=>∫x,inner ℝ (wn n x) (B (fn n x) (gn n x))) atTop
      (𝓝 (∫x,inner ℝ (w x) (B (f x) (g x)))) := by
  have hfc := toLp_tendsto hfn hf hfconv
  have hgc := toLp_tendsto hgn hg hgconv
  have hwc := toLp_tendsto hwn hw hwconv
  let L : Lp E p (volume : Measure Plane) →L[ℝ] Lp F q (volume : Measure Plane) →L[ℝ]
      Lp Plane 2 (volume : Measure Plane) := B.holderL volume p q 2
  have hprod : Tendsto (fun n=>L ((hfn n).toLp (fn n)) ((hgn n).toLp (gn n)))
      atTop (𝓝 (L (hf.toLp f) (hg.toLp g))) :=
    bilinear_tendsto L hfc hgc
  have hh := hwc.inner (𝕜:=ℝ) hprod
  have hlimit := (integral_eq_inner (p:=p) (q:=q) B hf hg hw).2
  change (∫x,inner ℝ (w x) (B (f x) (g x)))=inner ℝ (hw.toLp w) (L (hf.toLp f) (hg.toLp g)) at hlimit
  rw [←hlimit] at hh
  apply hh.congr'
  filter_upwards [] with n
  exact (integral_eq_inner (p:=p) (q:=q) B (hfn n) (hgn n) (hwn n)).2.symm

end EulerLean.Euler.BilinearWorkContinuity
