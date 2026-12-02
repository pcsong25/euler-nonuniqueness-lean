import EulerLean.Patch.BootstrapCoarserGraphGeometry
import EulerLean.Patch.BootstrapCoarserClock
import EulerLean.Patch.BootstrapOriginalGraphProducer

/-! Original-time material graph comparison for all coarser components.
The constants are fixed before the hierarchy scale and both Euler flows. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserGraphHistory
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ConfigurationField
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerCoordinatePhaseC1
open BootstrapRegimeComparison WeightedWienerSpace
open scoped ENNReal Topology

structure Parameters where
  Cy : ℝ
  Cphase : ℝ
  Cproj : ℝ
  Cp : ℝ
  Cchart : ℝ
  Cpatch : ℝ
  η₀ : ℝ
  τStar : ℝ
  Λ : ℝ
  Cg : ℝ
  J : ℝ

def Parameters.valid (K:Parameters) (κ:ℝ) : Prop :=
  1≤K.Cy ∧ 0<K.Cphase ∧ 0<comparisonConstant K.Cy K.Cphase ∧
  0<K.Cproj ∧ 0<K.Cp ∧ 1≤K.Cchart ∧ 1≤K.Cpatch ∧ K.η₀∈Ioo (0:ℝ) (1/128) ∧
  0<K.τStar ∧ 0<K.Λ ∧ 1≤K.Cg ∧ 0≤K.J ∧ K.Λ*K.τStar≤κ/4

private def analyticBound : ℝ :=
  let c:ℝ := 1/8
  7*((512/c^2)+(33554432/c^4)+(1179648/c^4)*(16/c)^2)*(16/c)

def Data {q L κ:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (hκ:0<κ) (K:Parameters)
    (n:ℕ) (T:ℝ) (G:Graphs n) : Prop :=
  GraphComparisonData (1/8) q L T κ K.Λ (1/2) (1/8) analyticBound K.Cg K.τStar K.J K.Cp
    K.Cchart K.Cpatch K.Cproj K.Cy K.Cphase (comparisonConstant K.Cy K.Cphase) hκ
    (fun _=>N) strength (fun mode=>(h.evolution mode).vorticity) (canonicalTags h) n G

def Parameters.produces (K:Parameters) {κ:ℝ} (hκ:0<κ) : Prop :=
  RawGraphApplication (1/8) (1/2) κ K.Λ (1/8) analyticBound K.Cg K.τStar K.J K.Cp K.Cchart K.Cpatch
    K.Cproj K.Cy K.Cphase (comparisonConstant K.Cy K.Cphase) K.η₀ hκ

theorem exists_producer {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ K.produces hκ := by
  obtain ⟨Cy,hy,Cphase,hPhase,hcompare,Cproj,hProj,Cp,hp,Cchart,hchart,Cpatch,hpatch,η₀,hη,
    τStar,hτ,Λ,hΛ,Cg,hCg,J,hJ,hclock,hraw⟩:=HierarchyMatchedLowerCoordinatePhaseC1.exists_constants
      (by norm_num:(0:ℝ)<1/8) (by norm_num) (by norm_num:(0:ℝ)<1/2) hκ hκmax
  let K:Parameters:=⟨Cy,Cphase,Cproj,Cp,Cchart,Cpatch,η₀,τStar,Λ,Cg,J⟩
  have hvalid:K.valid κ:=⟨hy,hPhase,hcompare,hProj,hp,hchart,hpatch,by norm_num at hη ⊢;exact hη,
    hτ,hΛ,hCg,hJ,hclock⟩
  have hApply:RawGraphApplication (1/8) (1/2) κ Λ (1/8) analyticBound Cg τStar J Cp Cchart Cpatch Cproj
      Cy Cphase (comparisonConstant Cy Cphase) η₀ hκ:=by
    intro H T q L δ n N
    simpa only [show (1/2:ℝ)/4=1/8 by norm_num,GraphComparisonData,analyticBound] using @hraw H T q L δ n N
  exact ⟨K,hvalid,hApply⟩

theorem histories_of_producer {κ:ℝ} {hκ:0<κ} {K:Parameters} (kv:K.valid κ) (producer:K.produces hκ) :
    ∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      C.cstar=1/8→2*C.hStar≤1/16→C.δstar≤1/16→C.δarc≤1/128→4≤C.c₀*C.Kout→
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {B:BootstrapRegimeComparison.Constants} {r:Reference},Regime C B r h H →
        0<T → T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        ∃G:Graphs n,Data h hκ K n T G := by
  intro q h3 C hC hcs hu hδ ha hk
  filter_upwards [BootstrapOriginalGraphProducer.eventually_from_geometry hκ
    kv.2.2.2.2.2.2.2.1.1 h3 hC.1 hC.2.1.le producer] with L physical
  intro N n hq h H T B r hg hT hTH hc
  let σ:=BootstrapCoarserGraphGeometry.allowance C h H n
  apply physical σ hT (hTH.trans hg.2.2.choose_spec.2.1.1.2) (hc.resolve_left (by decide)).1.le
  · exact fun _ _ _ j=>if_pos j.isLt
  · intro mode t ht
    rw [←hcs]
    exact BootstrapCoarserGraphGeometry.at_time hg (hcs.le.trans (by norm_num)) hu hδ ha hk hc hTH ht mode

theorem eventually_histories {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→∀C:BootstrapRegimeGeometry.Constants,C.positive→
      C.cstar=1/8→2*C.hStar≤1/16→C.δstar≤1/16→C.δarc≤1/128→4≤C.c₀*C.Kout→
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ}
        {B:BootstrapRegimeComparison.Constants} {r:Reference},Regime C B r h H →
        0<T → T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        ∃G:Graphs n,Data h hκ K n T G := by
  obtain ⟨K,kv,raw⟩:=exists_producer hκ hκmax
  exact ⟨K,kv,histories_of_producer kv raw⟩

end EulerLean.Patch.BootstrapCoarserGraphHistory
