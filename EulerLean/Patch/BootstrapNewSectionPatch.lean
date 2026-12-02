import EulerLean.Patch.BootstrapAccidentalPatchBoundary

/-! Physical patch initialization at a newly attained section, using
only the old-stage estimates strictly before it. No closed new regime or
new-stage analytic packet at the section is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNewSectionPatch
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapSectionTimes Definition41 BootstrapRegimeGeometry
open BootstrapSectionRestriction BootstrapChartAllowanceUniform BootstrapStaticCompatibility
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference} {h:Pair q L N hq}

/-- At a NEW positive hit, all earlier horizons are genuinely chart
prefixes by exact clipping. The same physical patch enters the arc. -/
theorem at_positive {S Ccap:ℝ} (h3:3≤q) (hC:C.positive) (hcap:C.Crot≤C.Carc)
    (hS:S∈Ioc (0:ℝ) 1) {n:ℕ} (hn:n<N)
    (hit:positive q L N n S C.hStar C.Rout (tags h)=some S)
    (before:∀H∈Ico (0:ℝ) S,Outputs C B h H Ccap):
    (∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
      (tags h 1 n i S)≤C.Crot) ∧
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] S,∀i:Fin 4,
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
        (tags h 1 n i t)<2*C.Carc:=by
  have hcl:S∈closure (Ico (0:ℝ) S):=by rw [closure_Ico hS.1.ne];exact ⟨hS.1.le,le_rfl⟩
  have sub:Ico (0:ℝ) S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩
  have old (t:ℝ) (ht:t∈Ico (0:ℝ) S) (i:Fin 4):
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t)≤C.Crot:=by
    have hp:positive q L N n t C.hStar C.Rout (tags h)=none:=by
      rw [positive_prefix h h3 ht.1 ⟨hS.1.le,hS.2⟩ ht.2.le,hit]
      simp only [clip,Option.bind_some,if_neg (not_le_of_gt ht.2)]
    have chart:inStage q L N n t C.hStar C.Rout (tags h) 1 .chart t:=
      Or.inr ⟨hn,fun u hu=>by rw [hp] at hu;cases hu⟩
    exact ((before t ht).1 ⟨ht.1,le_rfl⟩ hn.le 1 chart).1 t ⟨ht.1,le_rfl⟩ |>.1 i
  have bound (i:Fin 4):BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
      (tags h 1 n i S)≤C.Crot:=
    ContinuousWithinAt.closure_le hcl (((BootstrapNativePatchContinuity.quantity_continuous h h3 1 n i)
      S ⟨hS.1.le,hS.2⟩).mono sub) continuousWithinAt_const (fun t ht=>old t ht i)
  have harc:0<C.Carc:=by obtain ⟨_,_,_,_,_,_,_,_,_,ha,_⟩:=hC;exact ha
  refine ⟨bound,eventually_all.mpr fun i=>?_⟩
  exact ((BootstrapNativePatchContinuity.quantity_continuous h h3 1 n i) S ⟨hS.1.le,hS.2⟩).eventually_lt
    (show ContinuousWithinAt (fun _:ℝ=>2*C.Carc) (Icc (0:ℝ) 1) S from continuousWithinAt_const)
    ((bound i).trans_lt (hcap.trans_lt (by linarith only [harc])))

/-- At a NEW outgoing hit with a genuine earlier positive section, the
nearby earlier horizons are arc prefixes. Their original material cap
initializes the pair allowance at the SAME physical section. -/
theorem at_outgoing {S ts:ℝ} (h3:3≤q) (hC:C.positive) (hcap:C.Carc≤C.Cpair)
    (hS:S∈Ioc (0:ℝ) 1) {n:ℕ} (hn:n<N) (hTs:ts<S)
    (pos:positive q L N n S C.hStar C.Rout (tags h)=some ts)
    (hit:outgoing q L N n S C.hStar C.Rout (tags h)=some S)
    (before:∀H∈Ico (0:ℝ) S,ArcOutput C r h H):
    (∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
      (tags h 1 n i S)≤C.Carc) ∧
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] S,∀i:Fin 4,
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
        (tags h 1 n i t)<2*C.Cpair:=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  have sub:Ico (0:ℝ) S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩
  have self:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,t∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  have near:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,∀i:Fin 4,
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h 1 n i t)≤C.Carc:=by
    filter_upwards [self,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hTs)] with t ht hts
    have hp:positive q L N n t C.hStar C.Rout (tags h)=some ts:=by
      rw [positive_prefix h h3 ht.1 ⟨hS.1.le,hS.2⟩ ht.2.le,pos]
      exact clip_some.mpr ⟨rfl,hts⟩
    have ho:outgoing q L N n t C.hStar C.Rout (tags h)=none:=by
      rw [outgoing_prefix h h3 ht.1 ⟨hS.1.le,hS.2⟩ ht.2.le,hit]
      simp only [clip,Option.bind_some,if_neg (not_le_of_gt ht.2)]
    have arc:inStage q L N n t C.hStar C.Rout (tags h) 1 .arc t:=
      ⟨rfl,hn,⟨ts,hts,hp⟩,fun u hu=>by rw [ho] at hu;cases hu⟩
    obtain ⟨_,_,_,_,caps,_,_⟩:=before t ht t ⟨ht.1,le_rfl⟩ n arc
    exact fun i=>(caps i).1
  have bound (i:Fin 4):BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (S/tau q L n)
      (tags h 1 n i S)≤C.Carc:=
    le_of_tendsto (((BootstrapNativePatchContinuity.quantity_continuous h h3 1 n i)
      S ⟨hS.1.le,hS.2⟩).mono sub) (near.mono fun _ ht=>ht i)
  have hpair:0<C.Cpair:=by obtain ⟨_,_,_,_,_,_,_,_,_,_,hp,_⟩:=hC;exact hp
  refine ⟨bound,eventually_all.mpr fun i=>?_⟩
  exact ((BootstrapNativePatchContinuity.quantity_continuous h h3 1 n i) S ⟨hS.1.le,hS.2⟩).eventually_lt
    (show ContinuousWithinAt (fun _:ℝ=>2*C.Cpair) (Icc (0:ℝ) 1) S from continuousWithinAt_const)
    ((bound i).trans_lt (hcap.trans_lt (by linarith only [hpair])))

end EulerLean.Patch.BootstrapNewSectionPatch
