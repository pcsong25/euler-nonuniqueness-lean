import EulerLean.Patch.BootstrapInitialPhysicalSeed

/-! A single positive initial time for the physical action guard of every
chart in a finite pair, including all quiet levels and every ordinary
triggered level. The hierarchy scale is fixed before the finite minimum. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFiniteInitialAction
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1

def Bounds {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (h:Pair q L N hq) : Prop :=
  ∃T∈Ioc (0:ℝ) 1,∀(mode:Fin 2) (n:ℕ),n≤N → (mode=0 ∨ n<N) →
    let b:=Scales.h L^beta q+(eta q L n)^2/tau q L n
    let a:=action q L n (tags h mode)
    |BootstrapInitialActionSlope.rate h mode n 0|≤(C.CA-1)*b ∧
    (∀t∈Icc (0:ℝ) T,|a t-1|≤(C.CA-1)*b*t) ∧ ∀t∈Ioc (0:ℝ) T,|a t-1|<C.CA*b*t

theorem eventually_all {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hcs:C.cstar=1/8)
    (hrot:1≤C.Crot) (hCA:C.CA=1+|HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)|) (v:VortexState):
    ∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {ψ:ℝ},Prepared h C.BRef v ψ → Bounds C h := by
  classical
  let r:=C.cstar/32
  have hr:0<r:=by rw [show r=C.cstar/32 from rfl,hcs];norm_num
  have hrmax:r≤1/16:=by rw [show r=C.cstar/32 from rfl,hcs];norm_num
  have hB:=hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  let coef:=HierarchySourceActionIntegralC1.actionConstant (2*C.Crot)
  have hau:coef≤C.CA-1:=by rw [hCA];linarith only [le_abs_self coef]
  have hlt:coef<C.CA:=by linarith only [hau]
  filter_upwards [BootstrapInitialPatches.eventually_macro h3 hB hC.1 v,
    ReferenceBox.eventually_all_small h3 hB (by norm_num:(0:ℝ)<1/16),SourceEtaSmall.eventually_all_small h3 hr,
    BootstrapChartMaterial.eventually_chart_margins h3 hB hC.1 hr.le] with L hmacro width small scale
  intro N hq h ψ prep
  let J:=Fin 2 × Fin (N+1)
  let b:ℕ→ℝ:=fun n=>Scales.h L^beta q+(eta q L n)^2/tau q L n
  let P:=fun (j:J) (T:ℝ)=> (j.1=0 ∨ (j.2:ℕ)<N) →
    |BootstrapInitialActionSlope.rate h j.1 j.2 0|≤(C.CA-1)*b j.2 ∧
    (∀t∈Icc (0:ℝ) T,|action q L j.2 (tags h j.1) t-1|≤(C.CA-1)*b j.2*t) ∧
    ∀t∈Ioc (0:ℝ) T,|action q L j.2 (tags h j.1) t-1|<C.CA*b j.2*t
  have each (j:J):∃T∈Ioc (0:ℝ) 1,P j T:=by
    by_cases hm:j.1=0 ∨ (j.2:ℕ)<N
    · have hvar:1≤2*C.Crot:=by linarith only [hrot]
      obtain ⟨rate,T,hT,hT1,closed,strict⟩:=BootstrapInitialPhysicalSeed.exists_action_prefix (n:=j.2) h3 prep j.1
        scale.1 scale.2.1 hC.1 hC.2.1.le hvar hrmax (Nat.le_of_lt_succ j.2.isLt) hm width.2
        (small.2 j.2).2.1 (scale.2.2.2 j.2) (hmacro prep j.1)
      have hb:0≤b j.2:=add_nonneg (Real.rpow_nonneg (h_pos L).le _) (div_nonneg (sq_nonneg _) (tau_pos q L _).le)
      have paid:=mul_le_mul_of_nonneg_right hau hb
      exact ⟨T,⟨hT,hT1⟩,fun _=>⟨rate.trans paid,fun t ht=>(closed t ht).trans (mul_le_mul_of_nonneg_right paid ht.1),
        strict C.CA hlt⟩⟩
    · exact ⟨1,⟨zero_lt_one,le_rfl⟩,fun hj=>(hm hj).elim⟩
  choose T hT work using each
  let times:=Finset.univ.image T
  have hne:times.Nonempty:=Finset.univ_nonempty.image T
  let H:=times.min' hne
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (times.min'_mem hne)
  have hmin:T j=H:=hj
  have hH:H∈Ioc (0:ℝ) 1:=hmin ▸ hT j
  refine ⟨H,hH,?_⟩
  intro mode n hn hm
  let j:J:=(mode,⟨n,Nat.lt_succ_of_le hn⟩)
  have htj:H≤T j:=Finset.min'_le times _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  obtain ⟨slope,bound,strict⟩:=work j hm
  exact ⟨slope,fun t ht=>bound t ⟨ht.1,ht.2.trans htj⟩,fun t ht=>strict t ⟨ht.1,ht.2.trans htj⟩⟩

end EulerLean.Patch.BootstrapFiniteInitialAction
