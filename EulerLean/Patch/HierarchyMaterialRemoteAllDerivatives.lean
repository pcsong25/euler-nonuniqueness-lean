import EulerLean.Patch.HierarchyMaterialFiniteRate
import EulerLean.Patch.HierarchyMaterialSingleAllDerivatives

/-!
# All spatial orders of the actual remote hierarchy material integral

Source PDF p.32, the REMOTE contribution to the material half of (4.5).
Every original signed D2K row is integrable. The actual finite integral
is C-infinity in SPACE, and genuine finite-sum calculus identifies every
iterated real Frechet derivative before its norm is estimated.

The bound is (1048576/c)*8^m*m!*h^(2*beta-1)/d_n^m, and hence at most
(1048576/c)*8^m*m!/(tau_n^2*d_n^m). With m=nu-1 this is stronger than
the source (nu+2)! bound for all nu>=1. The constants precede every index,
cutoff and order. The direction is the literal FrozenComponentVelocity,
held fixed in SPACE; at P={i} it is proved equal to the actual nonself
field at b_i, with every companion patch retained and the self peak absent.

Both velocity decomposition and relative bounds are derived from genuine
current probability tags and current geometric pole gaps. No incoming
material, analytic or derivative bound is assumed. Same-index material
sources, the genuine centroid-average correction, identification of mixed
time derivatives and full (4.5) remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyMaterialRemoteAllDerivatives
open Set MeasureTheory Euler
open scoped ENNReal

theorem frozen_singleton_eq_nonself (q L:ℝ) (N n:ℕ) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (b:Fin 4→Plane) (i:Fin 4):
    FrozenComponentVelocity.physical q L N n ε μ b {i} i=
      HierarchyVelocitySplitting.nonself q L N n i ε μ (b i):=by
  simp only [FrozenComponentVelocity.physical,FrozenComponentVelocity.internal,
    Finset.erase_singleton,Finset.sum_empty,zero_add,Finset.sdiff_singleton_eq_erase,
    HierarchyVelocitySplitting.nonself]
  exact add_comm _ _

theorem all_orders {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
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
        ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→c*Scales.d q L k≤‖y-z‖) (m:ℕ):
    (∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      Integrable (ExteriorMaterialRate.materialDensity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z)
        x (FrozenComponentVelocity.physical q L N n ε μ b P i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ContDiffAt ℝ (⊤:ℕ∞) (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x ∧
      iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x=
        ∑k∈(Finset.range (N+1)).erase n,∑l:Fin 4,
          iteratedFDeriv ℝ m (ExteriorMaterialAnalytic.field
            (fun y=>(Scales.Gamma q L k*ε l)*μ k l y)
            (FrozenComponentVelocity.physical q L N n ε μ b P i)
            (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) x ∧
      ‖iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x‖≤
        (1048576/c)*8^m*(m.factorial:ℝ)*Scales.h L^(2*Scales.beta q-1)/(Scales.d q L n)^m ∧
      ‖iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x‖≤
        (1048576/c)*8^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m):=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  let F:ℕ→ℝ:=fun k=>
    Scales.Gamma q L k^2/(max (Scales.R L n) (Scales.R L k))^4+
    Scales.Gamma q L k*(MaterialExteriorHierarchySums.sourceSpeed q L n+
      MaterialExteriorHierarchySums.sourceSpeed q L k)/(max (Scales.R L n) (Scales.R L k))^3+
    Scales.h L^Scales.beta q*Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2
  have hSingle (k:ℕ) (hk:k∈s) (l:Fin 4):=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    exact HierarchyMaterialSingleAllDerivatives.all_orders hq hL hsep hδ hδmax hc hc1 hnN hkN
      (Finset.mem_erase.mp hk).1.symm ε hε μ b P i l Z x h1 hTop hpos hmass hcarrier
      hbi hx hpoint hpatch (hsame k hk l) m
  let T (k:ℕ) (l:Fin 4):Plane→(Plane→L[ℝ]Plane):=ExteriorMaterialAnalytic.field
    (fun y=>(Scales.Gamma q L k*ε l)*μ k l y)
    (FrozenComponentVelocity.physical q L N n ε μ b P i)
    (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))
  have hSmooth:ContDiffAt ℝ (⊤:ℕ∞) (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x:=
    ContDiffAt.sum (fun k hk=>ContDiffAt.sum (fun l (_:l∈Finset.univ)=>(hSingle k hk l).2.1))
  have hCm (k:ℕ) (hk:k∈s) (l:Fin 4):ContDiffAt ℝ m (T k l) x:=
    (hSingle k hk l).2.1.of_le (by exact_mod_cast (show (m:ℕ∞)≤⊤ from le_top))
  have hDeriv:iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x=
      ∑k∈s,∑l:Fin 4,iteratedFDeriv ℝ m (T k l) x:=by
    change iteratedFDeriv ℝ m (fun z=>∑k∈s,∑l:Fin 4,T k l z) x=_
    rw [iteratedFDeriv_fun_sum_apply
      (fun k hk=>ContDiffAt.sum (fun l (_:l∈Finset.univ)=>hCm k hk l))]
    exact Finset.sum_congr rfl (fun k hk=>iteratedFDeriv_fun_sum_apply (fun l (_:l∈Finset.univ)=>hCm k hk l))
  let C:ℝ:=(16384/c)*8^m*(m.factorial:ℝ)/(Scales.d q L n)^m
  have hd:0<Scales.d q L n:=Scales.d_pos q L n
  have hC:0≤C:=by dsimp only [C];positivity
  let v:=fun k l=>iteratedFDeriv ℝ m (T k l) x
  have hv:∀k∈s,∀l,‖v k l‖≤C*F k:=by
    intro k hk l
    exact (hSingle k hk l).2.2
  have hRaw:‖iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i) x‖≤
      (1048576/c)*8^m*(m.factorial:ℝ)*Scales.h L^(2*Scales.beta q-1)/(Scales.d q L n)^m:=by
    rw [hDeriv]
    calc
      _≤4*∑k∈s,C*F k:=HierarchyExteriorHessian.norm_four_sum_le s v _ hv
      _=(4*C)*(∑k∈s,F k):=by rw [←Finset.mul_sum];ring
      _≤(4*C)*(16*Scales.h L^(2*Scales.beta q-1)):=
        mul_le_mul_of_nonneg_left (MaterialExteriorHierarchySums.material_rhs_sum_le hq hL hsep hnN)
          (mul_nonneg (by norm_num) hC)
      _=_:=by dsimp only [C];ring

  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hh:Scales.h L^(2*Scales.beta q-1)≤1:=by
    apply Real.rpow_le_one (Scales.h_pos L).le
    · rw [Scales.h,Real.exp_le_one_iff]
      linarith only [hL0]
    · have hb:=Scales.one_lt_beta hq
      linarith only [hb]
  have ht:Scales.tau q L n≤1:=by
    rw [Scales.tau_eq_exp,Real.exp_le_one_iff]
    have hδq:0<Scales.delta q:=Scales.delta_pos hq
    have hα:0≤Scales.alpha q*(n:ℝ)^2:=mul_nonneg (Scales.alpha_pos hq).le (sq_nonneg _)
    nlinarith only [mul_nonneg hL0 (show 0≤Scales.delta q+Scales.alpha q*(n:ℝ)^2 by linarith)]
  have hClock:Scales.h L^(2*Scales.beta q-1)≤1/(Scales.tau q L n)^2:=
    hh.trans ((one_le_div (pow_pos (Scales.tau_pos q L n) 2)).mpr
      (pow_le_one₀ (Scales.tau_pos q L n).le ht))
  refine ⟨fun k hk l=>(hSingle k hk l).1,hSmooth,hDeriv,hRaw,hRaw.trans ?_⟩
  calc
    _≤(1048576/c)*8^m*(m.factorial:ℝ)*(1/(Scales.tau q L n)^2)/(Scales.d q L n)^m:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hClock (by positivity)) (by positivity)
    _=_:=by ring

end EulerLean.Patch.HierarchyMaterialRemoteAllDerivatives
