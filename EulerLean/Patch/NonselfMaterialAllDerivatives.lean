import EulerLean.Patch.HierarchyMaterialRemoteAllDerivatives
import EulerLean.Patch.CompanionMaterialAllDerivatives

/-!
# All-index derivatives of the actual frozen nonself material integral

Source PDF p.32, the material-INTEGRAL prerequisite of (4.5).
Only the observed core is omitted from the ORIGINAL signed material-row
sum. Every other hierarchy index and all three companions at the same
index are retained, with the actual canonical total source velocity.
The observer direction is literal FrozenComponentVelocity with P={i},
which equals the actual nonself point velocity and is fixed in SPACE.

Genuine original row integrability precedes finite derivative calculus.
Actual current probability/carrier/pole geometry derives the canonical
self split and every relative bound. The companion shear distance is
retained through self antisymmetrization and Cauchy, rather than replaced
by a possibly much larger h^beta*R_n core-speed error.

Uniformly before the order/index/cutoff, C=2097152/c^4 and B_an=8/c bound
D^m of this integral by C*B_an^m*m!/(tau_n^2*d_n^m). The explicit source
order corollary uses m=nu-1 and the paper's larger (nu+2)! for all nu>=1.
The actual centroid-average correction, identification of mixed TIME
and SPACE derivatives, joint time regularity and full (4.5) remain
separate. No assigned material, analytic or derivative bound is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialAllDerivatives
open Set MeasureTheory Euler

def field (q L:ℝ) (N n:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (i:Fin 4) (x:Plane):Plane→L[ℝ]Plane:=
  HierarchyMaterialFiniteRate.rate q L N n ε μ b {i} i x+
    CompanionMaterialAllDerivatives.field q L N n ε μ b i x

theorem coefficient_sum_le {c:ℝ} (hc:0<c) (hc1:c≤1) (m:ℕ):
    (1048576/c)*8^m+(65536/c^4)*(8/c)^m≤(2097152/c^4)*(8/c)^m:=by
  have hc4:c^4≤c:=by
    calc
      _=c*c^3:=by ring
      _≤c*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hc1) hc.le
      _=c:=mul_one c
  have hcoef:1048576/c≤1048576/c^4:=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hc4
  have h8:(8:ℝ)≤8/c:=(le_div_iff₀ hc).mpr (by linarith only [hc1])
  have hRem:(1048576/c)*8^m≤(1048576/c^4)*(8/c)^m:=
    mul_le_mul hcoef (pow_le_pow_left₀ (by norm_num) h8 m) (by positivity) (by positivity)
  calc
    _≤(1048576/c^4)*(8/c)^m+(65536/c^4)*(8/c)^m:=add_le_add hRem le_rfl
    _=(1114112/c^4)*(8/c)^m:=by ring
    _≤_:=mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hc.le 4)) (by positivity)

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
    (hxConfig:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx:‖x-b i‖≤c*Scales.d q L n/4)
    (hpatch:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame:∀k≤N,∀l:Fin 4,∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→c*Scales.d q L k≤‖y-z‖) (m:ℕ):
    (∀k≤N,∀l:Fin 4,k≠n∨l≠i→
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Scales.Gamma q L k*ε l)*μ k l y)
        x (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ContDiffAt ℝ (⊤:ℕ∞) (field q L N n ε μ b i) x ∧
      iteratedFDeriv ℝ m (field q L N n ε μ b i) x=
        iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b {i} i) x+
        iteratedFDeriv ℝ m (CompanionMaterialAllDerivatives.field q L N n ε μ b i) x ∧
      ‖iteratedFDeriv ℝ m (field q L N n ε μ b i) x‖≤
        (2097152/c^4)*(8/c)^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m):=by
  have hRemote:=HierarchyMaterialRemoteAllDerivatives.all_orders hq hL hsep hδ hδmax hc hc1 hnN
    ε hε μ b {i} i Z x h1 hTop hpos hmass hcarrier hbi hxConfig
    (by simp) (by simpa only [Finset.sdiff_singleton_eq_erase] using hpatch)
    (fun k hk l=>hsame k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) l) m
  have hComp:=CompanionMaterialAllDerivatives.all_orders hq hL hsep hδ hδmax hc hc1 hnN
    ε hε μ b i Z x h1 hTop hpos hmass hcarrier hbi hx hpatch (fun l _=>hsame n hnN l) m
  have hRows:∀k≤N,∀l:Fin 4,k≠n∨l≠i→
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Scales.Gamma q L k*ε l)*μ k l y)
        x (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume:=by
    intro k hk l hne
    by_cases hkn:k=n
    · subst k
      exact hComp.1 l (Finset.mem_erase.mpr ⟨by simpa using hne,Finset.mem_univ _⟩)
    · exact hRemote.1 k (Finset.mem_erase.mpr ⟨hkn,Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩) l
  have hSmooth:ContDiffAt ℝ (⊤:ℕ∞) (field q L N n ε μ b i) x:=hRemote.2.1.add hComp.2.1
  have hOrder:(m:WithTop ℕ∞)≤(⊤:ℕ∞):=by exact_mod_cast (show (m:ℕ∞)≤⊤ from le_top)
  have hJet:iteratedFDeriv ℝ m (field q L N n ε μ b i) x=
      iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b {i} i) x+
      iteratedFDeriv ℝ m (CompanionMaterialAllDerivatives.field q L N n ε μ b i) x:=
    fun_iteratedFDeriv_add_apply (hRemote.2.1.of_le hOrder) (hComp.2.1.of_le hOrder)
  have hd:=Scales.d_pos q L n
  have ht:=Scales.tau_pos q L n
  refine ⟨hRows,hSmooth,hJet,?_⟩
  rw [hJet]
  calc
    _≤‖iteratedFDeriv ℝ m (HierarchyMaterialFiniteRate.rate q L N n ε μ b {i} i) x‖+
        ‖iteratedFDeriv ℝ m (CompanionMaterialAllDerivatives.field q L N n ε μ b i) x‖:=norm_add_le _ _
    _≤(1048576/c)*8^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m)+
        (65536/c^4)*(8/c)^m*(m.factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^m):=
      add_le_add hRemote.2.2.2.2 hComp.2.2.2
    _=((1048576/c)*8^m+(65536/c^4)*(8/c)^m)*(m.factorial:ℝ)/
        ((Scales.tau q L n)^2*(Scales.d q L n)^m):=by ring
    _≤_:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coefficient_sum_le hc hc1 m) (by positivity)) (by positivity)

theorem source_order_bound {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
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
    (hxConfig:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx:‖x-b i‖≤c*Scales.d q L n/4)
    (hpatch:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame:∀k≤N,∀l:Fin 4,∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→c*Scales.d q L k≤‖y-z‖) (ν:ℕ) (hν:1≤ν):
    (∀k≤N,∀l:Fin 4,k≠n∨l≠i→
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Scales.Gamma q L k*ε l)*μ k l y)
        x (FrozenComponentVelocity.physical q L N n ε μ b {i} i)
        (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ContDiffAt ℝ (⊤:ℕ∞) (field q L N n ε μ b i) x ∧
      iteratedFDeriv ℝ (ν-1) (field q L N n ε μ b i) x=
        iteratedFDeriv ℝ (ν-1) (HierarchyMaterialFiniteRate.rate q L N n ε μ b {i} i) x+
        iteratedFDeriv ℝ (ν-1) (CompanionMaterialAllDerivatives.field q L N n ε μ b i) x ∧
      ‖iteratedFDeriv ℝ (ν-1) (field q L N n ε μ b i) x‖≤
        (2097152/c^4)*(8/c)^ν*((ν+2).factorial:ℝ)/((Scales.tau q L n)^2*(Scales.d q L n)^(ν-1)):=by
  have hh:=all_orders hq hL hsep hδ hδmax hc hc1 hnN ε hε μ b i Z x
    h1 hTop hpos hmass hcarrier hbi hxConfig hx hpatch hsame (ν-1)
  have hp:(8/c)^(ν-1)≤(8/c)^ν:=
    pow_le_pow_right₀ ((le_div_iff₀ hc).mpr (by linarith only [hc1]) : (1:ℝ)≤8/c) (by omega)
  have hFac:((ν-1).factorial:ℝ)≤((ν+2).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le (show ν-1≤ν+2 by omega)
  have hd:=Scales.d_pos q L n
  have ht:=Scales.tau_pos q L n
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hFac (by positivity) (by positivity)

end EulerLean.Patch.NonselfMaterialAllDerivatives
