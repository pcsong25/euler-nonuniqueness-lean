import EulerLean.Patch.HierarchyMaterialSpatialNorm
import EulerLean.Patch.TransportedHierarchyExterior
import EulerLean.Patch.HierarchyExteriorCoarseHessian
import EulerLean.Scales.ExteriorClockCosts

/-!
# Global raw exterior envelopes and genuine physical-clock rate costs

Source: PDF page30(4.1),(4.3),(4.4), proved on pages31--32.
Take the actual pointwise supremum over ALL closed times and histories
of the spatial extended essential norms. The material-integral envelope
also maximizes over EXACTLY the source's whole cluster and BOTH neutral
pairs, and every observed component in each set. Indices0..3 correspond
to the manuscript's1..4. An arbitrary history type includes the literal
source pair by choosing Fin2; no choice of a selected history or phase
precedes these suprema.

The original RLF/exact transports and initial data first give every-time
current1/top/nonnegativity/mass and actual carriers from TRUE OPEN stopped
essential supports. Genuine operator rows and their norm bounds then
establish all three RAW suprema finite BEFORE their real conversions.
No time measurability of the spatial norm functions is assumed or inferred.
The resulting GLOBAL envelopes are constants, hence genuinely integrable.
Their original physical four-term cost on any interval of length at most1
is bounded by(65856+131072/c)*h^beta, uniformly in every cutoff and index.

The material quantity here is the ORIGINAL D2K integral with the literal
canonical TOTAL density and physical frozen point velocity. Its temporal
identification with a material derivative remains separate, as does joint
space-time C-infinity and construction of the stopped geometric regime.
An arbitrary original transporting velocity is not silently identified
with that canonical total. This is a kernel-rate cost, not a completed
claim of source Lemma4.2 or its full analytic application.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyClockCost
open Set MeasureTheory Euler
open scoped ENNReal

/-- The whole cluster and the two neutral pairs; indices are zero-based. -/
def sourcePointSets:Finset (Finset (Fin 4)):=
  {Finset.univ,{0,2},{1,3}}

def gradientRaw {ι:Type*} (q L δ T:ℝ) (N n:ℕ) (ε:Fin 4→ℝ)
    (μ:ι→ℕ→Fin 4→ℝ→Plane→ℝ) (Z:ι→ℝ→Plane):ℝ≥0∞:=
  ⨆κ,⨆t∈Icc (0:ℝ) T,eLpNorm
    (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ κ k j t))) ⊤
    ((volume:Measure Plane).restrict
      (Metric.ball (Z κ t+(Scales.R L n:Plane)) (2*δ*Scales.R L n)))

def hessianRaw {ι:Type*} (q L δ T:ℝ) (N n:ℕ) (ε:Fin 4→ℝ)
    (μ:ι→ℕ→Fin 4→ℝ→Plane→ℝ) (Z:ι→ℝ→Plane):ℝ≥0∞:=
  ⨆κ,⨆t∈Icc (0:ℝ) T,eLpNorm
    (fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ κ k j t)))) ⊤
    ((volume:Measure Plane).restrict
      (Metric.ball (Z κ t+(Scales.R L n:Plane)) (2*δ*Scales.R L n)))

def materialRaw {ι:Type*} (q L δ T:ℝ) (N n:ℕ) (ε:Fin 4→ℝ)
    (μ:ι→ℕ→Fin 4→ℝ→Plane→ℝ) (Z:ι→ℝ→Plane)
    (b:ι→ℝ→Fin 4→Plane):ℝ≥0∞:=
  ⨆κ,⨆t∈Icc (0:ℝ) T,⨆P∈sourcePointSets,⨆i∈P,eLpNorm
    (HierarchyMaterialFiniteRate.rate q L N n ε (fun k j=>μ κ k j t) (b κ t) P i) ⊤
    ((volume:Measure Plane).restrict
      (Metric.ball (Z κ t+(Scales.R L n:Plane)) (2*δ*Scales.R L n)))

theorem bounds_and_cost {ι:Type*} {T q L δ c a b:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) (hab:a≤b) (hlen:b-a≤1) {n N:ℕ} (hnN:n≤N)
    {u X Y:ι→ℝ→Plane→Plane} (hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T (u κ) (X κ) (Y κ))
    (μ:ι→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ι→ℕ→Fin 4→Plane→ℝ)
    (htransport:∀κ,∀k≤N,∀j,Flow.ExactTransportOn T (μ κ k j) (μ₀ κ k j) (X κ))
    (h1:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) 1 volume)
    (hTop:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) ⊤ volume)
    (hpos₀:∀κ,∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ₀ κ k j y)
    (hmass₀:∀κ,∀k≤N,∀j,(∫y:Plane,μ₀ κ k j y)=1)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (Z:ι→ℝ→Plane)
    (centers:ι→ℝ→Fin 4→Plane)
    (hsupport:∀κ,∀t∈Icc (0:ℝ) T,∀k≤N,∀j,
      SourceEssentialSupport.essentialSupport (μ κ k j t)⊆
        Metric.ball (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k))
    (hbi:∀κ,∀t∈Icc (0:ℝ) T,∀P∈sourcePointSets,∀i∈P,centers κ t i∈
      Metric.closedBall (Z κ t+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀κ,∀t∈Icc (0:ℝ) T,∀P∈sourcePointSets,∀i∈P,∀j∈P.erase i,
      c*Scales.d q L n≤‖centers κ t i-centers κ t j‖)
    (hpatch:∀κ,∀t∈Icc (0:ℝ) T,∀P∈sourcePointSets,∀i∈P,∀j∈Finset.univ\P,∀ᵐy ∂(volume:Measure Plane),
      μ κ n j t y≠0→c*Scales.d q L n≤‖centers κ t i-y‖)
    (hsame:∀κ,∀t∈Icc (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy ∂(volume:Measure Plane),μ κ k l t y≠0→
        ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ κ k j t z≠0→c*Scales.d q L k≤‖y-z‖):
    let A:=gradientRaw q L δ T N n ε μ Z
    let B:=materialRaw q L δ T N n ε μ Z centers
    let H:=hessianRaw q L δ T N n ε μ Z
    (A≤ENNReal.ofReal (64*Scales.h L^Scales.beta q) ∧ A<⊤ ∧
      A.toReal≤64*Scales.h L^Scales.beta q) ∧
    (B≤ENNReal.ofReal ((131072/c)*Scales.h L^(2*Scales.beta q-1)) ∧ B<⊤ ∧
      B.toReal≤(131072/c)*Scales.h L^(2*Scales.beta q-1)) ∧
    (H≤ENNReal.ofReal (256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))) ∧ H<⊤ ∧
      H.toReal≤256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))) ∧
    IntervalIntegrable (fun _:ℝ=>Scales.ExteriorClockCosts.physicalCost q L n
      A.toReal B.toReal H.toReal) volume a b ∧
    (∫_t in a..b,Scales.ExteriorClockCosts.physicalCost q L n A.toReal B.toReal H.toReal)≤
      (65856+131072/c)*Scales.h L^Scales.beta q:=by
  let A:=gradientRaw q L δ T N n ε μ Z
  let B:=materialRaw q L δ T N n ε μ Z centers
  let H:=hessianRaw q L δ T N n ε μ Z
  have hp (κ:ι) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (j:Fin 4):
      MemLp (μ κ k j t) 1 volume ∧ MemLp (μ κ k j t) ⊤ volume ∧
        (∀ᵐy ∂(volume:Measure Plane),0≤μ κ k j t y) ∧ (∫y:Plane,μ κ k j t y)=1:=by
    have hInv:=(hflow κ).inverse_at t ht
    have hback:μ κ k j t=ᵐ[volume](μ₀ κ k j)∘Y κ t:=
      (hInv.transport_iff (μ κ k j t) (μ₀ κ k j)).mp (htransport κ k hk j t ht)
    have hp:=ActiveTransportTransfer.properties_of_original_transport hInv (htransport κ k hk j t ht)
      (memLp_one_iff_integrable.mp (h1 κ k hk j)) (hpos₀ κ k hk j)
    exact ⟨(memLp_congr_ae hback).mpr ((h1 κ k hk j).comp_measurePreserving hInv.inverse_measurePreserving),
      (memLp_congr_ae hback).mpr ((hTop κ k hk j).comp_measurePreserving hInv.inverse_measurePreserving),
      hp.2.1,hp.2.2.trans (hmass₀ κ k hk j)⟩
  have hcarrier (κ:ι) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (j:Fin 4):
      ∀ᵐy ∂(volume:Measure Plane),
        y∉Metric.closedBall (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ κ k j t y=0:=by
    have hz:=SourceEssentialSupport.ae_zero_outside (hp κ t ht k hk j).1.aestronglyMeasurable
      (hp κ t ht k hk j).2.2.1
    filter_upwards [hz] with y hy hout
    apply hy
    intro hmem
    exact hout (Metric.ball_subset_closedBall (hsupport κ t ht k hk j hmem))
  have hA:A≤ENNReal.ofReal (64*Scales.h L^Scales.beta q):=by
    apply iSup_le
    intro κ
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact (HierarchyExteriorSpatialRegularity.gradient_essential_norm_bound hq hL hsep hδ hδmax
      hnN ε hε (fun k j=>μ κ k j t) (Z κ t)
      (fun k hk j=>memLp_one_iff_integrable.mp (hp κ t ht k hk j).1)
      (fun k hk j=>(hp κ t ht k hk j).2.2.1) (fun k hk j=>(hp κ t ht k hk j).2.2.2)
      (hcarrier κ t ht)).2.1
  have hB:B≤ENNReal.ofReal ((131072/c)*Scales.h L^(2*Scales.beta q-1)):=by
    apply iSup_le
    intro κ
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    apply iSup_le
    intro P
    apply iSup_le
    intro hP
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact (HierarchyMaterialSpatialNorm.essential_norm_bound hq hL hsep hδ hδmax hc hc1 hnN
      ε hε (fun k j=>μ κ k j t) (centers κ t) P i (Z κ t)
      (fun k hk j=>(hp κ t ht k hk j).1) (fun k hk j=>(hp κ t ht k hk j).2.1)
      (fun k hk j=>(hp κ t ht k hk j).2.2.1) (fun k hk j=>(hp κ t ht k hk j).2.2.2)
      (hcarrier κ t ht) (hbi κ t ht P hP i hi) (hpoint κ t ht P hP i hi) (hpatch κ t ht P hP i hi) (hsame κ t ht)).2.2.1
  have hH:H≤ENNReal.ofReal (256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))):=by
    apply iSup_le
    intro κ
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    simpa only [mul_assoc] using
      (HierarchyExteriorCoarseHessian.hessian_essential_norm_bound hq hL hδ hδmax hnN ε hε
        (fun k j=>μ κ k j t) (Z κ t)
        (fun k hk j=>memLp_one_iff_integrable.mp (hp κ t ht k hk j).1)
        (fun k hk j=>(hp κ t ht k hk j).2.2.1) (fun k hk j=>(hp κ t ht k hk j).2.2.2)
        (hcarrier κ t ht)).2.1
  have hAfinite:=hA.trans_lt ENNReal.ofReal_lt_top
  have hBfinite:=hB.trans_lt ENNReal.ofReal_lt_top
  have hHfinite:=hH.trans_lt ENNReal.ofReal_lt_top
  have haReal:A.toReal≤64*Scales.h L^Scales.beta q:=by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le))
  have hbReal:B.toReal≤(131072/c)*Scales.h L^(2*Scales.beta q-1):=by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by norm_num) hc.le)
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le))
  have hhReal:H.toReal≤256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)):=by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hH).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (mul_nonneg
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)))
  have hCost:=Scales.ExteriorClockCosts.constant_integrated_cost_bound
    (CA:=64) (CB:=131072/c) (CH:=256) hq (Scales.L_pos_of_log_eight_le hL).le n hab hlen
    (by norm_num) (div_nonneg (by norm_num) hc.le) (by norm_num)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg haReal hbReal hhReal
  have he:(64:ℝ)+131072/c+256+256^2=65856+131072/c:=by ring
  rw [he] at hCost
  exact ⟨⟨hA,hAfinite,haReal⟩,⟨hB,hBfinite,hbReal⟩,⟨hH,hHfinite,hhReal⟩,hCost⟩

end EulerLean.Patch.TransportedHierarchyClockCost
