import EulerLean.Patch.BootstrapCoarserMaximumRate
import EulerLean.Patch.BootstrapFineImpulseInequality

/-! Transfer the finite maximum to the chart and material graphs retained
on the actual stopped prefix, then put its physical right slope on the receiver clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserMaximumTransfer
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral BootstrapCoarserEnvelope
open scoped Topology
open private ActualCoarsePreliminaryMaximum.physical_to_observed from EulerLean.Patch.ActualCoarsePreliminaryMaximum

def price {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (B:BootstrapRegimeComparison.Constants)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : ℝ :=
  let p:=positionRatio q L n
  let τ:=tau q L n
  let t:=time te τ s
  let E:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t
  let D:=actualDifference q L te n (tags h) Φ s
  let Xi:=‖actualImpulse q L te n (tags h) Φ s‖
  (outerRatio q L n+τ*Scales.h L^beta q)*E+p^3*BootstrapImpulsePrice.fineMaximum p D+
    p^2*Xi+epsilon q L n*(1+t/τ)^4+(eta q L n)^2

def AtTime {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (B:BootstrapRegimeComparison.Constants)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s M:ℝ) : Prop :=
  let E:=fun v=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) v)
  ∀e>0,∀ᶠv:ℝ in 𝓝[>] 0,(E (s+v)-E s)/v≤M*price h B n Φ G te s+e

private theorem pay {a E p F F₀ Xi η ε x Ct:ℝ} (ha:0≤a) (hE:0≤E) (hp:0≤p) (hF:0≤F)
    (hle:F₀≤F) (hi:0≤Xi) (he:0≤ε) (hx:0≤x) (hc:0≤Ct) :
    a*E+p^3*F₀+p^2*Xi+η^2+Ct*ε*(1+x)^2≤(1+Ct)*(a*E+p^3*F+p^2*Xi+ε*(1+x)^4+η^2) := by
  have hs:1≤(1+x)^2:=by nlinarith only [hx,sq_nonneg x]
  have hpw:(1+x)^2≤(1+x)^4:=by nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (1+x))]
  have hF':p^3*F₀≤p^3*F:=mul_le_mul_of_nonneg_left hle (pow_nonneg hp 3)
  have htail:=mul_le_mul_of_nonneg_left hpw (mul_nonneg hc he)
  have hh:0≤a*E+p^3*F+p^2*Xi+η^2:=by positivity
  nlinarith only [hF',htail,mul_nonneg hc hh,mul_nonneg he (pow_nonneg (by linarith:0≤1+x) 4)]

theorem at_time {q L κ te S s Mc M:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (C:BootstrapRegimeGeometry.Constants)
    (r:Reference) (B:BootstrapRegimeComparison.Constants) (K:Parameters) (Φ:Phases n) (G G₀:Graphs n)
    (h3:3≤q) (hl:Real.log 8≤L) (hs:s∈Ioo (0:ℝ) S)
    (ht:time te (tau q L n) s∈Icc (0:ℝ) 1) (hc:0≤Mc) (hΛ:B.Λ=K.Λ)
    (hM:Mc*(1+BootstrapCoarserSourceWeights.coefficient C r)≤M)
    (hEq:∀v∈Icc (0:ℝ) S,coordinateMaximum q L κ K.Λ (canonicalTags h) n Φ G₀ (time te (tau q L n) v)=
      coordinateMaximum q L B.κ K.Λ (tags h) n Φ G (time te (tau q L n) v))
    (hr:BootstrapCoarserMaximumRate.BoundAtTail h κ K.Λ Mc n Φ G₀ (time te (tau q L n) s)
      (BootstrapCoarserSourceWeights.coefficient C r*epsilon q L n*(1+time te (tau q L n) s/tau q L n)^2)) :
    AtTime h B n Φ G te s M := by
  let τ:=tau q L n
  let t:=time te τ s
  let p:=positionRatio q L n
  let μ:=canonicalTags h
  let E:=coordinateMaximum q L κ K.Λ μ n Φ G₀
  let D:=actualDifference q L te n (tags h) Φ s
  let D₀:=actualDifference q L te n μ Φ s
  let Xi:=‖p⁻¹ • D.2.2‖
  let Ct:=BootstrapCoarserSourceWeights.coefficient C r
  let Tail:=Ct*epsilon q L n*(1+t/τ)^2
  have hτ:=tau_pos q L n
  have hp:=positionRatio_pos q L n
  have hE:0≤E t:=by unfold E coordinateMaximum;positivity
  have he:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hl) q n).le
  have hCt:0≤Ct:=(BootstrapCoarserSourceWeights.positive C r).le
  have hF:0≤BootstrapImpulsePrice.fineMaximum p D:=(norm_nonneg _).trans (le_max_left _ _)
  have hsmall:=BootstrapImpulsePrice.norm_le_fine hp ((positionRatio_le_one_eighth h3 hl n).trans (by norm_num)) D
  have hd:D₀=D:=by
    dsimp only [D₀,D,actualDifference]
    rw [BootstrapCoarserParameterFlow.parameters_eq h h3 ht 1,BootstrapCoarserParameterFlow.parameters_eq h h3 ht 0]
  have hA:0≤outerRatio q L n+τ*Scales.h L^beta q:=add_nonneg (outer_nonneg ..)
    (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _))
  have hEtrue:E t=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t:=by rw [hΛ];exact hEq s (Ioo_subset_Icc_self hs)
  let B₀:=Mc*envelope q L n (E t) ‖D₀‖ ‖p⁻¹ • D₀.2.2‖ Tail
  have hcst:envelope q L n (E t) ‖D₀‖ ‖p⁻¹ • D₀.2.2‖ Tail≤(1+Ct)*price h B n Φ G te s:=by
    rw [hd]
    have raw:=pay (η:=eta q L n) hA hE hp.le hF hsmall (norm_nonneg (p⁻¹ • D.2.2)) he
      (div_nonneg ht.1 hτ.le) hCt
    have hprice:price h B n Φ G te s=(outerRatio q L n+τ*Scales.h L^beta q)*(E t)+
        p^3*BootstrapImpulsePrice.fineMaximum p D+p^2*Xi+epsilon q L n*(1+t/τ)^4+(eta q L n)^2:=by
      rw [hEtrue]
      rfl
    rw [hprice]
    exact raw
  have hP:0≤price h B n Φ G te s:=by
    change 0≤(outerRatio q L n+τ*Scales.h L^beta q)*_+p^3*BootstrapImpulsePrice.fineMaximum p D+
      p^2*Xi+epsilon q L n*(1+t/τ)^4+(eta q L n)^2
    rw [←hEtrue]
    positivity
  have hbudget:B₀≤M*price h B n Φ G te s:=
    (mul_le_mul_of_nonneg_left hcst hc).trans ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hM hP))
  have hNative:=ActualCoarsePreliminaryMaximum.physical_to_observed (f:=E) (tin:=te) (s:=s) (B:=B₀) hτ hr
  have hne:∀ᶠv:ℝ in 𝓝[>] 0,s+v∈Ioo (0:ℝ) S:=by
    have hh:ContinuousAt (fun v:ℝ=>s+v) 0:=continuousAt_const.add continuousAt_id
    exact ((hh.eventually (isOpen_Ioo.mem_nhds (show s+0∈Ioo (0:ℝ) S by simpa only [add_zero] using hs)))).filter_mono nhdsWithin_le_nhds
  intro e he₁
  filter_upwards [hNative e he₁,hne] with v hv hv'
  change (E (time te τ (s+v))-E t)/v≤B₀+e at hv
  dsimp only [E] at hv
  rw [hEq (s+v) (Ioo_subset_Icc_self hv'),hEq s (Ioo_subset_Icc_self hs),←hΛ] at hv
  exact hv.trans (add_le_add hbudget le_rfl)

end EulerLean.Patch.BootstrapCoarserMaximumTransfer
