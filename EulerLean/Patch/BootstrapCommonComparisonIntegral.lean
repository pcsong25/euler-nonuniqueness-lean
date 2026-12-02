import EulerLean.Patch.BootstrapComparisonSuprema
import EulerLean.Patch.BootstrapComparisonPreprice
import EulerLean.Patch.BootstrapReceiverTriangularBounds
import EulerLean.Patch.BootstrapComparisonIntegral
import EulerLean.Patch.BootstrapUpperSamplingContinuity
import EulerLean.Patch.BootstrapChartClock

/-! The comparison contribution to (5.22) for the common graph selection and the
actual expanding weight. The pre-limit estimate retains the elapsed subinterval and scale powers. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCommonComparisonIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapChartMaterial BootstrapCoarserGraphHistory
open SourceNormalizationJetsC1 CurrentWeightedDifferenceIntegral ReceiverFineWeightedIntegral
open HierarchyQuietSelectedLowerCoordinateC1 HierarchySourceCurrentWeightedDefectC1
open scoped Topology

def cost (q L:ℝ) (n:ℕ) (v:ℝ) : ℝ :=
  (1+v)^2*(ReferenceBox.width q L n+(positionRatio q L n)^2+(eta q L n)^2/epsilon q L n)

def Bound {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S D:ℝ) : Prop :=
  let a:=nativeRate h n te
  let ε:=epsilon q L n
  let EU:=(ReceiverMaterialSupremum.errors ε (ReceiverMaterialSupremum.components q L B.κ B.Λ te S n
    (tags h) Φ G (rate h te n Φ))).1
  let R:=MaterialReceiverExpandingEquation.comparison q L te n (fun mode=>(h.evolution mode).vorticity)
    (canonicalTags h) (Φ (Fin.last n))
  IntegrableOn (fun s=>weight a s*|R s|) (Icc 0 S) ∧
    ∀U∈Icc (0:ℝ) S,(∫s in 0..U,weight a s*|R s|)/ε≤D*cost q L n U*(1+EU)

/-- The weighted comparison remainder on the given phase and graph paths throughout a single
closed receiver interval. This form also applies to paths selected by the measured equation. -/
theorem eventually_price {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q→
      ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → ∀(B:BootstrapRegimeComparison.Constants),
      B.admissible → C.cstar=1/8 → 16≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∃D≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},
        Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        ∀n<N,∀(Φ:Phases n) (G:Graphs n) (te S:ℝ),
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
          (∀s∈Icc (0:ℝ) S, At C B h n Φ G te (time te (tau q L n) s)) →
          Bound B h n Φ G te S D := by
  dsimp only
  intro q h3 C r hr B hB hcs hKout hu hδ ha hk hκeq hΛ
  obtain ⟨M,hM,_,_,hpoint⟩:=BootstrapReceiverTriangularBounds.eventually_on_charts hκ hκmax
    h3 C r hr B hB hcs hu hδ ha hk hκeq hΛ
  have hc₁:0≤BootstrapComparisonSuprema.coefficient B:=by
    unfold BootstrapComparisonSuprema.coefficient
    linarith only [hB.2.2.1,hB.2.2.2.1]
  have hCs:=hB.2.2.2.2.2.2.2.2.2.1.le
  obtain ⟨D₀,hD₀,hpay⟩:=BootstrapComparisonPreprice.eventually_price h3 hM hc₁
    BootstrapQuietOffsetGrowth.coefficient_pos.le
  refine ⟨D₀,hD₀,?_⟩
  filter_upwards [hpoint,hpay,BootstrapComparisonRateFloor.eventually_rates h3 C hr.1 hu hδ,
    BootstrapChartClock.eventually_preentry_clock h3 C B (add_nonneg hCs hr.1.2.2.2.2.2.2.2.1.le) zero_lt_one,
    eventually_scale_admissible h3] with L hpoint hIntegral hrates hclock hl
  intro N hq h H hg hzero n hn Φ G te S hit hS hend hc hats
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
  have hcost:=hIntegral n te S EU a R E X he.1 hAge hS hEU haI hPos hRI
  have paid:=hcost (by
    intro s hs
    have hs':=Ioo_subset_Icc_self hs
    have ht:t s∈Ioo (0:ℝ) T:=
      ⟨add_pos_of_nonneg_of_pos he.1 (mul_pos hτ hs.1),add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)⟩
    have hX:X s≤1:=by simpa only [hNorm s] using (hats s hs').2.2.2.2.2.2.2.1
    refine ⟨norm_nonneg _,hX,?_,?_,?_⟩
    · rw [hWeight s hs'];exact (hw s hs').1
    · rw [hWeight s hs'];exact (hw s hs').2
    · have hh:=(hpoint hg hzero (hH S htEnd) hc hAt.1 te s ht (hAt.2.1 _ (htime s hs'))).1
      have hp (b:Fin 2):=BootstrapCoarserParameterFlow.parameters_eq h h3
        ⟨(hH s hs').1,(hH s hs').2.trans hg.2.2.choose_spec.2.1.1.2⟩ b n (Φ (Fin.last n) b)
      dsimp only [BootstrapPhysicalComparison.Estimate] at hh
      rw [hp 1,hp 0] at hh
      exact hh)
  refine ⟨paid.1,fun u hu=>?_⟩
  simpa only [cost,mul_assoc] using paid.2 u hu


end EulerLean.Patch.BootstrapCommonComparisonIntegral
