import EulerLean.Patch.HierarchyMaterialSingleRate
import EulerLean.Patch.HierarchyExteriorHessian

/-!
# The actual finite signed material integral and its uniform bound

Source: PDF pages 30--32, the two inequalities of (4.3) at a fixed time.
Every original D2K source row is integrable before the finite signed
material integral is bounded. The actual canonical total velocity, frozen
observed point velocity and all four transported components of every
other index are retained. The same-index pole factor c is fixed BEFORE
the arbitrary cutoff. The bound is (131072/c)*h^(2*beta-1).

Inputs are current probability tags, finite L-infinity membership and
actual geometric component gaps. Neither a material norm nor a velocity
decomposition or relative-speed estimate is assumed. This bounds the
actual integral; transport FTC and time regularity must identify it with
the material derivative before the complete Lemma4.2 is claimed.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyMaterialFiniteRate
open Set MeasureTheory Euler
open scoped ENNReal

def rate (q L:ℝ) (N n:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i:Fin 4) (x:Plane):Plane→L[ℝ]Plane:=
  ∑k∈(Finset.range (N+1)).erase n,∑l:Fin 4,
    ∫y:Plane,ExteriorMaterialRate.materialDensity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z)
      x (FrozenComponentVelocity.physical q L N n ε μ b P i)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)) y

theorem bound {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i:Fin 4) (Z x:Plane)
    (h1:∀j≤N,∀a,MemLp (μ j a) 1 volume) (hTop:∀j≤N,∀a,MemLp (μ j a) ⊤ volume)
    (hpos:∀j≤N,∀a,∀ᵐy ∂(volume:Measure Plane),0≤μ j a y)
    (hmass:∀j≤N,∀a,(∫y:Plane,μ j a y)=1)
    (hcarrier:∀j≤N,∀a,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a y=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,c*Scales.d q L n≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐy ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame:∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
        ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→c*Scales.d q L k≤‖y-z‖):
    (∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      Integrable (ExteriorMaterialRate.materialDensity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z)
        x (FrozenComponentVelocity.physical q L N n ε μ b P i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ‖rate q L N n ε μ b P i x‖≤(131072/c)*Scales.h L^(2*Scales.beta q-1):=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  let F:ℕ→ℝ:=fun k=>
    Scales.Gamma q L k^2/(max (Scales.R L n) (Scales.R L k))^4+
    Scales.Gamma q L k*(MaterialExteriorHierarchySums.sourceSpeed q L n+
      MaterialExteriorHierarchySums.sourceSpeed q L k)/(max (Scales.R L n) (Scales.R L k))^3+
    Scales.h L^Scales.beta q*Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2
  have hSingle (k:ℕ) (hk:k∈s) (l:Fin 4):=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    exact HierarchyMaterialSingleRate.bound hq hL hsep hδ hδmax hc hc1 hnN hkN
      (Finset.mem_erase.mp hk).1.symm ε hε μ b P i l Z x h1 hTop hpos hmass hcarrier
      hbi hx hpoint hpatch (hsame k hk l)
  let v:ℕ→Fin 4→Plane→L[ℝ]Plane:=fun k l=>
    ∫y:Plane,ExteriorMaterialRate.materialDensity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z)
      x (FrozenComponentVelocity.physical q L N n ε μ b P i)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)) y
  have hv:∀k∈s,∀l,‖v k l‖≤(2048/c)*F k:=by
    intro k hk l
    exact (hSingle k hk l).2
  refine ⟨fun k hk l=>(hSingle k hk l).1,?_⟩
  change ‖∑k∈s,∑l:Fin 4,v k l‖≤_
  calc
    _≤4*∑k∈s,(2048/c)*F k:=HierarchyExteriorHessian.norm_four_sum_le s v _ hv
    _=(4*(2048/c))*(∑k∈s,F k):=by rw [←Finset.mul_sum];ring
    _≤(4*(2048/c))*(16*Scales.h L^(2*Scales.beta q-1)):=
      mul_le_mul_of_nonneg_left (MaterialExteriorHierarchySums.material_rhs_sum_le hq hL hsep hnN)
        (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hc.le))
    _=(131072/c)*Scales.h L^(2*Scales.beta q-1):=by ring

end EulerLean.Patch.HierarchyMaterialFiniteRate
