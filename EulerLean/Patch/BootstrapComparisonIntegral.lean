import EulerLean.Patch.BootstrapComparisonSuprema
import EulerLean.Patch.BootstrapComparisonIntegralBound
import EulerLean.Patch.BootstrapUpperSamplingContinuity
import EulerLean.Patch.BootstrapChartClock

/-! The comparison contribution to (5.22) with the physical expanding
rate. The tolerance is fixed before the scale, the cutoff, the receiver
and every endpoint of its native interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapChartMaterial BootstrapCoarserGraphHistory
open SourceNormalizationJetsC1 CurrentWeightedDifferenceIntegral ReceiverFineWeightedIntegral
open HierarchyQuietSelectedLowerCoordinateC1 HierarchySourceCurrentWeightedDefectC1
open scoped Topology

def Bound {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S tol:ℝ) : Prop :=
  let a:=nativeRate h n te
  let ε:=epsilon q L n
  let EU:=(ReceiverMaterialSupremum.errors ε (ReceiverMaterialSupremum.components q L B.κ B.Λ te S n
    (tags h) Φ G (rate h te n Φ))).1
  let R:=MaterialReceiverExpandingEquation.comparison q L te n (fun mode=>(h.evolution mode).vorticity)
    (canonicalTags h) (Φ (Fin.last n))
  IntegrableOn (fun s=>weight a s*|R s|) (Icc 0 S) ∧
    ∀U∈Icc (0:ℝ) S,(∫s in 0..U,weight a s*|R s|)/ε≤tol*(1+EU)

/-- The weighted comparison remainder on the given phase and graph paths throughout a single
closed receiver interval. This form also applies to paths selected by the measured equation. -/
theorem eventually_on_prefix_of_zero {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→
      ∀(C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants),
      C.positive → B.admissible → C.cstar=1/8 → 16≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ}
        {r:Reference},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        ∀n<N,∀(Φ:Phases n) (G:Graphs n) (te S:ℝ),
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
          (∀s∈Icc (0:ℝ) S, At C B h n Φ G te (time te (tau q L n) s)) →
          Bound B h n Φ G te S tol := by
  obtain ⟨K,hK,hphys⟩:=BootstrapPhysicalComparison.eventually_on_charts_of_zero hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C B hC hB hcs hKout hu hδ ha hk hκeq hΛ
  obtain ⟨M,hM,hpoint⟩:=hphys h3 C B hC hB hcs hu hδ ha hk hκeq hΛ
  have hc₁:0≤BootstrapComparisonSuprema.coefficient B:=by
    unfold BootstrapComparisonSuprema.coefficient
    linarith only [hB.2.2.1,hB.2.2.2.1]
  have hCs:=hB.2.2.2.2.2.2.2.2.2.1.le
  intro tol htol
  filter_upwards [hpoint,BootstrapComparisonIntegralBound.eventually_small h3 hM hc₁
    BootstrapQuietOffsetGrowth.coefficient_pos.le hCs htol,BootstrapComparisonRateFloor.eventually_rates h3 C hC hu hδ,
    BootstrapChartClock.eventually_preentry_clock h3 C B (add_nonneg hCs hC.2.2.2.2.2.2.2.1.le) zero_lt_one,
    eventually_scale_admissible h3] with L hpoint hIntegral hrates hclock hl
  intro N hq h H r hg hzero n hn Φ G te S hit hS
  dsimp only
  intro hend hc hats
  let τ:=tau q L n
  let t:=time te τ
  let T:=t S
  let D:=actualDifference q L te n (tags h) Φ
  let E:=fun s=>‖D s‖+coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s)
  let α:=positionRatio q L n
  let X:=fun s=>‖α⁻¹ • (D s).2.2‖
  let ε:=epsilon q L n
  let a:=nativeRate h n te
  let aΦ:=rate h te n Φ
  let v:=ReceiverMaterialSupremum.components q L B.κ B.Λ te S n (tags h) Φ G aΦ
  let EU:=(ReceiverMaterialSupremum.errors ε v).1
  let R:=MaterialReceiverExpandingEquation.comparison q L te n (fun mode=>(h.evolution mode).vorticity)
    (canonicalTags h) (Φ (Fin.last n))
  change ∀s∈Icc (0:ℝ) S, At C B h n Φ G te (t s) at hats
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hit
  have hτ:0<τ:=tau_pos q L n
  have hAge:te/τ≤1:=(hclock hg hn te he (fun u hu=>(Option.some.inj (hit.symm.trans hu)).le)).le
  have htime (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc te T:=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have hH (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) H:=
    ⟨he.1.trans (htime s hs).1,(htime s hs).2.trans hend⟩
  have chart (s:ℝ) (hs:s∈Icc (0:ℝ) S):=BootstrapCoarserCharts.charts_on_prefix hc le_rfl (htime s hs).2
  have htEnd:S∈Icc (0:ℝ) S:=⟨hS,le_rfl⟩
  have hAt:=hats S htEnd
  have hNorm (s:ℝ):(t s-te)/tau q L n=s:=by
    change (te+τ*s-te)/τ=s
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hIntΦ:IntegrableOn aΦ (Icc 0 S):=by simpa only [hNorm S] using hAt.2.2.1
  have hSched:S≤B.Csched*(1+ell q L n):=by simpa only [hNorm S] using hAt.2.2.2.2.2.2.2.2.2.2.2.1
  have hRate:EqOn aΦ a (Icc (0:ℝ) S):=by
    intro s hs
    have hshape (b:Fin 2):=canonical_shape_parameters h h3 b n (Φ (Fin.last n) b)
      ⟨(hH s hs).1,(hH s hs).2.trans hg.2.2.choose_spec.2.1.1.2⟩
      ((hg.2.2.choose_spec.2.1.2.2 b n hn.le _ (hH s hs)).2.2.2.2.1 (chart s hs b)).1
    exact congrArg₂ SourceSaddleRateDifference.effectiveRate (hshape 1).symm (hshape 0).symm
  have hWeight (s:ℝ) (hs:s∈Icc (0:ℝ) S):weight a s=weight aΦ s:=by
    unfold weight
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    have hh:u∈Icc (0:ℝ) s:=by simpa only [uIcc_of_le hs.1] using hu
    exact (hRate ⟨hh.1,hh.2.trans hs.2⟩).symm
  have haI:IntegrableOn a (Icc 0 S):=hIntΦ.congr
    ((ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc).mono (fun _ hs=>hRate hs))
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) S):0≤a s:=
    (div_nonneg lambda_pos.le (by norm_num)).trans (hrates hg (hH s hs) (chart s hs 1)).1
  have hRI:IntegrableOn R (Icc 0 S):=(BootstrapUpperSamplingContinuity.on_prefix hg hl.1 hl.2 hKout hu hδ
    he.1 hS hend hc hAt.1 0).2.2
  have hw:=BootstrapComparisonSuprema.on_prefix h3 hl.1 hB hS hAt
  have hEU:0≤EU:=mul_nonneg (inv_nonneg.mpr (epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le) v.expanding.coe_nonneg
  apply hIntegral n te S EU a R E X he.1 hAge hS hSched hEU haI hPos hRI
  intro s hs
  have hs':=Ioo_subset_Icc_self hs
  have ht:t s∈Ioo (0:ℝ) T:=
    ⟨add_pos_of_nonneg_of_pos he.1 (mul_pos hτ hs.1),add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)⟩
  have hX:X s≤1:=by simpa only [hNorm s] using (hats s hs').2.2.2.2.2.2.2.1
  refine ⟨norm_nonneg _,hX,?_,?_,?_⟩
  · rw [hWeight s hs'];exact (hw s hs').1
  · rw [hWeight s hs'];exact (hw s hs').2
  · have hh:=hpoint hg hzero (hH S htEnd) hc Φ hAt.1 G te s ht (hAt.2.1 _ (htime s hs'))
    have hp (b:Fin 2):=BootstrapCoarserParameterFlow.parameters_eq h h3
      ⟨(hH s hs').1,(hH s hs').2.trans hg.2.2.choose_spec.2.1.1.2⟩ b n (Φ (Fin.last n) b)
    dsimp only [BootstrapPhysicalComparison.Estimate] at hh
    rw [hp 1,hp 0] at hh
    exact hh

theorem eventually_on_regime_of_zero {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→
      ∀(C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants),
      C.positive → B.admissible → C.cstar=1/8 → 16≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ}
        {r:Reference},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        ∀n<N,∃(Φ:Phases n) (G:Graphs n),∀te S,
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
          At C B h n Φ G te T ∧ Bound B h n Φ G te S tol := by
  obtain ⟨K,hK,all⟩:=eventually_on_prefix_of_zero hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C B hC hB hcs hKout hu hδ ha hk hκeq hΛ tol htol
  filter_upwards [all h3 C B hC hB hcs hKout hu hδ ha hk hκeq hΛ tol htol] with L onPrefix
  intro N hq h H r hg hzero n hn
  obtain ⟨Φ,G,huse⟩:=hg.2.2.choose_spec.2.2.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te S hit hS
  dsimp only
  intro hend hc
  have he:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hit).1
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) S):At C B h n Φ G te (time te (tau q L n) s):=by
    have hτ:0≤tau q L n:=(tau_pos q L n).le
    have hstart:te≤time te (tau q L n) s:=le_add_of_nonneg_right (mul_nonneg hτ hs.1)
    have hstop:time te (tau q L n) s≤time te (tau q L n) S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)
    exact huse te _ ⟨he.trans hstart,hstop.trans hend⟩ ⟨hn,hit,hstart,
      BootstrapCoarserCharts.charts_on_prefix hc le_rfl hstop 1⟩
  exact ⟨hAt S ⟨hS,le_rfl⟩,onPrefix hg hzero n hn Φ G te S hit hS hend hc hAt⟩

theorem eventually_on_regime {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→
      ∀(C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants),
      C.positive → B.admissible → C.cstar=1/8 → 16≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ}
        {r:Reference} {P ψ:ℝ} {w:VortexState},Regime C B r h H → Prepared h P w ψ →
        ∀n<N,∃(Φ:Phases n) (G:Graphs n),∀te S,
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
          At C B h n Φ G te T ∧ Bound B h n Φ G te S tol := by
  obtain ⟨K,hK,all⟩:=eventually_on_regime_of_zero hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C B hC hB hcs hKout hu hδ ha hk hκeq hΛ tol htol
  filter_upwards [all h3 C B hC hB hcs hKout hu hδ ha hk hκeq hΛ tol htol] with L useAt
  intro N hq h H r P ψ w hg hp
  exact useAt hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapComparisonIntegral
