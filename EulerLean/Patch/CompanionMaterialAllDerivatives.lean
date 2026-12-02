import EulerLean.Patch.HierarchyMaterialRemoteAllDerivatives
import EulerLean.Patch.DistanceWeightedMaterialAllDerivatives
import EulerLean.Patch.SameIndexRelativeNonselfSpeed
import EulerLean.Patch.SameIndexMaterialArithmetic

/-!
# Every spatial order of the actual companion material integral

Source PDF p.32, the same-index material contribution to (4.5).
The source velocity is the ORIGINAL canonical total density and the
observer direction is its literal frozen nonself point velocity, with
P={i}. All three other components at index n remain actual patch fields.
The relative bound is DERIVED by a remote-field mean-value estimate on
one convex receiving ball and actual same-index source pole gaps.

The true distance-weighted shear term is retained through kernel decay,
self antisymmetrization and Cauchy estimates. A coarse source radius is
used only for qualitative integral analyticity and disappears from all
norms. Genuine original material rows precede finite derivative
linearity. On the actual c*d_n/4 observation ball the bound is
(65536/c^4)*(8/c)^m*m!/(tau_n^2*d_n^m), for every m>=0.

No relative-speed, decomposition, analytic certificate, material norm or
jet is supplied. The direction is constant in SPACE. The geometric
current carriers and pole gaps are honest stopped-regime inputs. This
bounds the actual spatial derivatives of the material INTEGRAL; actual
centroid-average corrections, mixed time identification and full (4.5)
remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.CompanionMaterialAllDerivatives
open Set MeasureTheory Euler

/-- Only the observed core is omitted; all actual companion material integrals remain. -/
def field (q L:ℝ) (N n:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (i:Fin 4) (x:Plane):Plane→L[ℝ]Plane:=
  ∑l∈Finset.univ.erase i,ExteriorMaterialAnalytic.field
    (fun y=>(Scales.Gamma q L n*ε l)*μ n l y)
    (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
    (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)) x

theorem all_orders {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (i:Fin 4) (Z x:Plane)
    (h1:∀k≤N,∀j,MemLp (μ k j) 1 volume) (hTop:∀k≤N,∀j,MemLp (μ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx:‖x-b i‖≤c*Scales.d q L n/4)
    (hpatch:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame:∀l∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),μ n l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ n j z≠0→c*Scales.d q L n≤‖y-z‖) (m:ℕ):
    (∀l∈Finset.univ.erase i,
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Scales.Gamma q L n*ε l)*μ n l y)
        x (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ContDiffAt ℝ (⊤:ℕ∞) (field q L N n ε μ b i) x ∧
      iteratedFDeriv ℝ m (field q L N n ε μ b i) x=
        ∑l∈Finset.univ.erase i,iteratedFDeriv ℝ m (ExteriorMaterialAnalytic.field
          (fun y=>(Scales.Gamma q L n*ε l)*μ n l y)
          (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
          (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) x ∧
      ‖iteratedFDeriv ℝ m (field q L N n ε μ b i) x‖≤
        (65536/c^4)*(8/c)^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m):=by
  let d:=c*Scales.d q L n
  have hd:0<d:=mul_pos hc (Scales.d_pos q L n)
  let A:=Scales.h L^Scales.beta q
  have hA:0<A:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hΓ:0<Scales.Gamma q L n:=Scales.Gamma_pos q L n
  let s:=Finset.univ.erase i
  let T (l:Fin 4):Plane→(Plane→L[ℝ]Plane):=ExteriorMaterialAnalytic.field
    (fun y=>(Scales.Gamma q L n*ε l)*μ n l y)
    (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
    (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))
  have hSingle (l:Fin 4) (hl:l∈s):
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Scales.Gamma q L n*ε l)*μ n l y)
        x (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume ∧
      ContDiffAt ℝ (⊤:ℕ∞) (T l) x ∧
      ‖iteratedFDeriv ℝ m (T l) x‖≤
        (16384/c^4)*(8/c)^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m):=by
    have hRel:=SameIndexRelativeNonselfSpeed.active_relative_bound hq hL hsep hδ hδmax hd hnN
      ε hε μ (b i) i l Z (fun k hk j=>memLp_one_iff_integrable.mp (h1 k hk j)) hpos hmass hcarrier hbi hpatch (hsame l hl)
    have hGap:∀ᵐy ∂(volume:Measure Plane),μ n l y≠0→d/2≤‖x-y‖:=by
      filter_upwards [hpatch l hl] with y hy hn
      have hx':‖b i-x‖≤d/4:=by simpa only [norm_sub_rev] using hx
      linarith [norm_sub_le_norm_sub_add_norm_sub (b i) x y,hy hn]
    have hRelX:∀ᵐy ∂(volume:Measure Plane),μ n l y≠0→
        ‖FrozenComponentVelocity.physical q L N n ε μ b {i} i-
          HierarchyVelocitySplitting.nonself q L N n l ε μ y‖≤8*Scales.Gamma q L n/d+(128*A)*‖x-y‖:=by
      rw [HierarchyMaterialRemoteAllDerivatives.frozen_singleton_eq_nonself]
      filter_upwards [hRel,hGap] with y hy hg hn
      have hxy:‖b i-y‖≤2*‖x-y‖:=by
        have hx':‖b i-x‖≤d/4:=by simpa only [norm_sub_rev] using hx
        linarith [norm_sub_le_norm_sub_add_norm_sub (b i) x y,hg hn]
      calc
        _≤8*Scales.Gamma q L n/d+(64*A)*(2*‖x-y‖):=
          (hy hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by positivity)))
        _=_:=by ring
    have hSource:∀ᵐy ∂(volume:Measure Plane),μ n l y≠0→
        ‖x-y‖≤‖x-(Z+(Scales.R L n:Plane))‖+δ*Scales.R L n:=by
      filter_upwards [hcarrier n hnN l] with y hy hn
      have hyin:y∈Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
        by_contra hh
        exact hn (hy hh)
      have hh:‖(Z+(Scales.R L n:Plane))-y‖≤δ*Scales.R L n:=by
        simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hyin
      exact (norm_sub_le_norm_sub_add_norm_sub x (Z+(Scales.R L n:Plane)) y).trans (add_le_add le_rfl hh)
    have hfield:∀ᵐy ∂(volume:Measure Plane),(Scales.Gamma q L n*ε l)*μ n l y≠0→
        canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) y=
          canonicalVelocity (fun z=>(Scales.Gamma q L n*ε l)*μ n l z) y+
            HierarchyVelocitySplitting.nonself q L N n l ε μ y:=
      Filter.Eventually.of_forall (fun y _=>(CanonicalHierarchyComponent.canonical_total_eq_component q L hnN l ε μ h1 hTop y).2)
    have hh:=DistanceWeightedMaterialAllDerivatives.signed_probability_all_orders
      (h1 n hnN l) (hTop n hnN l) (hpos n hnN l) (hmass n hnN l) (Scales.Gamma_pos q L n).le (hε l)
      (CanonicalHierarchyComponent.nonself_aestronglyMeasurable q L hnN l ε μ (fun k hk j=>(h1 k hk j).aestronglyMeasurable))
      (half_pos hd) (by positivity : 0≤8*Scales.Gamma q L n/d) (by positivity : 0≤128*A)
      hSource hGap hRelX hfield m
    refine ⟨hh.1,hh.2.1,hh.2.2.trans ?_⟩
    exact SameIndexMaterialArithmetic.hierarchy_companion_bound hq (Scales.L_pos_of_log_eight_le hL).le hc hc1 n m
  have hC:ContDiffAt ℝ (⊤:ℕ∞) (field q L N n ε μ b i) x:=
    ContDiffAt.sum (fun l hl=>(hSingle l hl).2.1)
  have hDeriv:iteratedFDeriv ℝ m (field q L N n ε μ b i) x=
      ∑l∈s,iteratedFDeriv ℝ m (T l) x:=by
    exact iteratedFDeriv_fun_sum_apply (fun l hl=>(hSingle l hl).2.1.of_le
      (by exact_mod_cast (show (m:ℕ∞)≤⊤ from le_top)))
  let C:ℝ:=(16384/c^4)*(8/c)^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m)
  have hC0:0≤C:=by have ht:=Scales.tau_pos q L n;have hd:=Scales.d_pos q L n;dsimp only [C];positivity
  refine ⟨fun l hl=>(hSingle l hl).1,hC,hDeriv,?_⟩
  rw [hDeriv]
  calc
    _≤∑l∈s,C:=(norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl=>(hSingle l hl).2.2))
    _=3*C:=by simp [s,Finset.card_erase_of_mem]
    _≤4*C:=by linarith only [hC0]
    _=_:=by dsimp only [C];ring

end EulerLean.Patch.CompanionMaterialAllDerivatives
