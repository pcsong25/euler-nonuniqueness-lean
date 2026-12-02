import EulerLean.Patch.HierarchyExteriorAllDerivatives
import EulerLean.Patch.CompanionPatchAllDerivatives
import EulerLean.Patch.HierarchyVelocitySplitting

/-!
# All spatial orders of the literal finite nonself field

Source: PDF page32, the SPATIAL first inequality of(4.5). The field is
EXACTLY HierarchyVelocitySplitting.nonself: every other index plus the
three genuine same-index companion canonical patch fields. Positive
active gaps and probability data prove ALL original signed kernel/DK
rows integrable. Genuine C-infinity and exact finite iterated derivative
linearity are established before either field's norm is estimated.

The remote mass-sum estimate and actual same-index Cauchy estimate combine
with C(c)=128/c^2 and B_an(c)=8/c, fixed before EVERY cutoff and derivative
order. Both constants are at least1 for0<c<=1. The resulting bound is
C(c)*B_an(c)^nu*nu!/(tau_k*d_k^(nu-1)) for every nu>=1, using the ORIGINAL
physical hierarchy clock. No source-density height value, spatial jet,
derivative bound, material derivative or joint space-time smoothness is
supplied. The current stopped carriers and receiving/same-index gaps are
honest geometric inputs; the actual common stopped-regime producer and
the material part of(4.5) remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.NonselfSpatialAllDerivatives
open Set MeasureTheory Euler

def boundConstant (c:ℝ):ℝ:=128/c^2

def analyticAllowance (c:ℝ):ℝ:=8/c

theorem constants_ge_one {c:ℝ} (hc:0<c) (hc1:c≤1):
    1≤boundConstant c ∧ 1≤analyticAllowance c:=by
  have hsq:c^2≤1:=by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  constructor
  · exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith)
  · apply (by norm_num : (1:ℝ)≤8).trans
    exact (le_div_iff₀ hc).mpr (by nlinarith)

theorem coefficient_sum_le {c:ℝ} (hc:0<c) (hc1:c≤1) (ν:ℕ):
    64*8^ν+(8/c)*(4/c)^ν≤boundConstant c*analyticAllowance c^ν:=by
  change 64*8^ν+(8/c)*(4/c)^ν≤(128/c^2)*(8/c)^ν
  have hsq:c^2≤c:=by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  have h64:(64:ℝ)≤64/c^2:=(le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith)
  have h8coef:(8:ℝ)/c≤8/c^2:=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc) hsq
  have h8:(8:ℝ)≤8/c:=(le_div_iff₀ hc).mpr (by nlinarith)
  have h4:(4:ℝ)/c≤8/c:=div_le_div_of_nonneg_right (by norm_num) hc.le
  calc
    _≤(64/c^2)*(8/c)^ν+(8/c^2)*(8/c)^ν:=add_le_add
      (mul_le_mul h64 (pow_le_pow_left₀ (by norm_num) h8 ν) (by positivity) (by positivity))
      (mul_le_mul h8coef (pow_le_pow_left₀ (by positivity) h4 ν) (by positivity) (by positivity))
    _=(72/c^2)*(8/c)^ν:=by ring
    _≤(128/c^2)*(8/c)^ν:=mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c)) (by positivity)

theorem all_orders {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) {k N:ℕ} (hkN:k≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (i:Fin 4) (Z x:Plane)
    (h1:∀j≤N,∀l,Integrable (μ j l) volume)
    (hpos:∀j≤N,∀l,∀ᵐy ∂(volume:Measure Plane),0≤μ j l y)
    (hmass:∀j≤N,∀l,(∫y:Plane,μ j l y)=1)
    (hcarrier:∀j≤N,∀l,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j l y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k))
    (hgap:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      μ k j y≠0→c*Scales.d q L k≤‖x-y‖)
    (ν:ℕ) (hν:1≤ν):
    (∀j≤N,∀l,j≠k∨l≠i→
      Integrable (fun y:Plane=>((Scales.Gamma q L j*ε l)*μ j l y) • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>((Scales.Gamma q L j*ε l)*μ j l y) • fderiv ℝ kernel (x-y)) volume) ∧
    ContDiffAt ℝ (⊤:ℕ∞) (HierarchyVelocitySplitting.nonself q L N k i ε μ) x ∧
    iteratedFDeriv ℝ ν (HierarchyVelocitySplitting.nonself q L N k i ε μ) x=
      (∑j∈(Finset.range (N+1)).erase k,∑l:Fin 4,
        (Scales.Gamma q L j*ε l) • iteratedFDeriv ℝ ν (canonicalVelocity (μ j l)) x)+
      ∑l∈Finset.univ.erase i,(Scales.Gamma q L k*ε l) •
        iteratedFDeriv ℝ ν (canonicalVelocity (μ k l)) x ∧
    ‖iteratedFDeriv ℝ ν (HierarchyVelocitySplitting.nonself q L N k i ε μ) x‖≤
      boundConstant c*analyticAllowance c^ν*(ν.factorial:ℝ)/
        (Scales.tau q L k*(Scales.d q L k)^(ν-1)):=by
  have hRemote:=HierarchyExteriorAllDerivatives.all_orders hq hL hsep hδ hδmax hkN ε hε μ Z x
    h1 hpos hmass hcarrier hx ν hν
  have hComp:=CompanionPatchAllDerivatives.all_orders (Scales.Gamma_pos q L k).le hc
    (Scales.d_pos q L k) ε hε (μ k) i x
    (fun j _=>h1 k hkN j) (fun j _=>hpos k hkN j) (fun j _=>hmass k hkN j) hgap ν
  have hRows:∀j≤N,∀l,j≠k∨l≠i→
      Integrable (fun y:Plane=>((Scales.Gamma q L j*ε l)*μ j l y) • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>((Scales.Gamma q L j*ε l)*μ j l y) • fderiv ℝ kernel (x-y)) volume:=by
    intro j hj l hne
    by_cases hjk:j=k
    · subst j
      have hli:l≠i:=by simpa using hne
      exact hComp.1 l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ _⟩)
    · have hjmem:j∈(Finset.range (N+1)).erase k:=
        Finset.mem_erase.mpr ⟨hjk,Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
      have hh:=hRemote.1 j hjmem l
      constructor
      · exact (hh.1.smul (Scales.Gamma q L j*ε l)).congr
          (Filter.Eventually.of_forall (fun y=>by simp only [Pi.smul_apply,mul_smul]))
      · exact (hh.2.smul (Scales.Gamma q L j*ε l)).congr
          (Filter.Eventually.of_forall (fun y=>by simp only [Pi.smul_apply,mul_smul]))
  have hSmooth:ContDiffAt ℝ (⊤:ℕ∞) (HierarchyVelocitySplitting.nonself q L N k i ε μ) x:=
    hRemote.2.1.add hComp.2.1
  have hOrder:(ν:WithTop ℕ∞)≤(⊤:ℕ∞):=by exact_mod_cast (show (ν:ℕ∞)≤⊤ from le_top)
  have hJet:iteratedFDeriv ℝ ν (HierarchyVelocitySplitting.nonself q L N k i ε μ) x=
      iteratedFDeriv ℝ ν (HierarchyExteriorFiniteGradient.field q L N k ε μ) x+
      iteratedFDeriv ℝ ν (CompanionPatchAllDerivatives.field (Scales.Gamma q L k) ε (μ k) i) x:=by
    exact fun_iteratedFDeriv_add_apply (hRemote.2.1.of_le hOrder) (hComp.2.1.of_le hOrder)
  have hCompBound:‖iteratedFDeriv ℝ ν
      (CompanionPatchAllDerivatives.field (Scales.Gamma q L k) ε (μ k) i) x‖≤
      (8/c)*(4/c)^ν*(ν.factorial:ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1)):=
    hComp.2.2.2.trans_eq (CompanionPatchAllDerivatives.clock_form_eq
      (Scales.Gamma_pos q L k) hc (Scales.d_pos q L k) hν)
  refine ⟨hRows,hSmooth,hJet.trans (congrArg₂ (·+·) hRemote.2.2.1 hComp.2.2.1),?_⟩
  rw [hJet]
  calc
    _≤‖iteratedFDeriv ℝ ν (HierarchyExteriorFiniteGradient.field q L N k ε μ) x‖+
        ‖iteratedFDeriv ℝ ν (CompanionPatchAllDerivatives.field (Scales.Gamma q L k) ε (μ k) i) x‖:=
      norm_add_le _ _
    _≤64*8^ν*(ν.factorial:ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1))+
        (8/c)*(4/c)^ν*(ν.factorial:ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1)):=
      add_le_add hRemote.2.2.2.2 hCompBound
    _=(64*8^ν+(8/c)*(4/c)^ν)*(ν.factorial:ℝ)/
        (Scales.tau q L k*(Scales.d q L k)^(ν-1)):=by ring
    _≤boundConstant c*analyticAllowance c^ν*(ν.factorial:ℝ)/
        (Scales.tau q L k*(Scales.d q L k)^(ν-1)):=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coefficient_sum_le hc hc1 ν) (by positivity))
        (mul_nonneg (Scales.tau_pos q L k).le (pow_nonneg (Scales.d_pos q L k).le _))

end EulerLean.Patch.NonselfSpatialAllDerivatives
