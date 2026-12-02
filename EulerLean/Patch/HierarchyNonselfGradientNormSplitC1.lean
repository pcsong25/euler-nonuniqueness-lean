import EulerLean.Patch.HierarchyNonselfGradientNormScalingC1
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Actual fixed-query raw norm split of the full nonself gradient

Source PDF27,48 graph rows. SAME original canonical/tag transports and
CURRENT honest geometry derive every donor's genuine K/DK rows and FD
before actual partial-gradient continuity on the ENTIRE physical receiver
ball. The lower field retains THREE companions, the nth source ALL FOUR
tags and the two smaller-source tails their separate original cutoffs.

Every partial raw MemLp-top membership/finiteness precedes raw Minkowski
and all real conversions. Existing actual normalization then retains the
native tau_k factor. No temporal integrability, tau_n conversion, graph
matching outside the common cutoff, tail bound or relative envelope is
assumed or concluded. There is no source/age/phase reset.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNonselfGradientNormSplitC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- OUTPUT-only literal partial fields, genuine raw norms and their split. -/
def Bounds (q L R:ℝ) (k n:ℕ) (N:Fin 2→ℕ) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (s:ℝ) :Prop :=
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let t:=time 0 τ s
  let b:=fun a=>center (μ a k i t)
  let low:=fun a=>HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ a j l t)
  let mid:=fun a=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) n
  let tail:=fun a=>HierarchyNormalizedRemoteSplit.upper q L (N a) n ε (μ a) t
  let Vp:=fun a u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u)
  let Vn:=fun a=>velocity 0 τ d (Vp a)
  let bn:=fun a v=>center (CanonicalSpatialRescaling.density d 1 (μ a k i (time 0 τ v)))
  let F:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (fun u=>center (μ 0 k i u)) (fun u=>center (μ 1 k i u)) t
  let A:=fun w=>fderiv ℝ (low 0) (b 0+w)-fderiv ℝ (low 1) (b 1+w)
  let B:=fun w=>fderiv ℝ (mid 0) (b 0+w)-fderiv ℝ (mid 1) (b 1+w)
  let C:=fun a w=>fderiv ℝ (tail a) (b a+w)
  let m:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*R))
  let AF:=eLpNorm F ⊤ m
  let AL:=eLpNorm A ⊤ m
  let AN:=eLpNorm B ⊤ m
  let AT:=fun a=>eLpNorm (C a) ⊤ m
  ContinuousOn A (Metric.closedBall (0:Plane) (d*R)) ∧
    ContinuousOn B (Metric.closedBall (0:Plane) (d*R)) ∧
    (∀a,ContinuousOn (C a) (Metric.closedBall (0:Plane) (d*R))) ∧
    MemLp A ⊤ m ∧ MemLp B ⊤ m ∧ (∀a,MemLp (C a) ⊤ m) ∧
    AF<⊤ ∧ AL<⊤ ∧ AN<⊤ ∧ (∀a,AT a<⊤) ∧
    AF≤AL+AN+(AT 0+AT 1) ∧
    TranslatedGradientDifference.norm R (Vn 0) (Vn 1) (bn 0) (bn 1) s≤
      τ*(AL.toReal+AN.toReal+((AT 0).toReal+(AT 1).toReal))

/-- Constant actual source data on a genuine compact off-pole receiver/source tube. -/
private theorem gradient_on_ball {μ:Plane→ℝ} (h1:MemLp μ 1 volume)
    {a b:Plane} {r s:ℝ}
    (hCarrier:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b s→μ y=0)
    (hGap:∀x∈Metric.closedBall a r,∀y∈Metric.closedBall b s,x-y≠0) :
    (∀x∈Metric.closedBall a r,
      Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ y • KernelGradient.gradient (x-y)) volume ∧
      DifferentiableAt ℝ (canonicalVelocity μ) x) ∧
    ContinuousOn (fderiv ℝ (canonicalVelocity μ)) (Metric.closedBall a r) :=by
  let K: Set (Plane×Plane):=(Metric.closedBall a r).prod (Metric.closedBall b s)
  have hK:IsCompact K:=(isCompact_closedBall a r).prod (isCompact_closedBall b s)
  have hOff:K⊆OffSourceGradientTransport.offDiagonal:=fun p hp=>hGap p.1 hp.1 p.2 hp.2
  have hTube (x:Metric.closedBall a r):∀ᵐy∂(volume:Measure Plane),μ y≠0→((x:Plane),y)∈K:=by
    filter_upwards [hCarrier] with y hy hactive
    refine ⟨x.property,?_⟩
    by_contra hout
    exact hactive (hy hout)
  have hC:=OffSourceGradientContinuity.continuous_gradient hK hOff
    (fun _:Metric.closedBall a r=>μ) (fun _=>h1) continuous_const
    (fun x:Metric.closedBall a r=>(x:Plane)) continuous_subtype_val hTube
  obtain ⟨g,hg,hKg⟩:=OffSourceGradientOperatorRows.exists_uniform_gap hK hOff
  refine ⟨?_,continuousOn_iff_continuous_domRestrict.mpr hC.2⟩
  intro x hx
  have hGapActual:∀ᵐy∂(volume:Measure Plane),μ y≠0→g≤‖x-y‖:=
    (hTube ⟨x,hx⟩).mono (fun y hy hn=>hKg (x,y) (hy hn))
  have hh:=OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp h1) aemeasurable_id hg hGapActual
  exact ⟨hh.1,hh.2.1,hh.2.2.differentiableAt⟩

theorem at_time {q L δ R sC ellC:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ)
    (hδmax:δ≤1/64) {k n:ℕ} (hR:0<R) (hrMacro:Scales.d q L k*R≤δ*Scales.R L k)
    (hComp:Scales.d q L k*R+sC<ellC) (hkn:k<n) (N:Fin 2→ℕ) (hnN:∀b,n≤N b)
    (i:Fin 4) (ε:Fin 4→ℝ)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {Ω₀:Fin 2→Plane→ℝ}
    {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))
    (hΩtr:∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))
    (hΩ1:∀b,MemLp (Ω₀ b) 1 volume) (hΩTop:∀b,MemLp (Ω₀ b) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀b j, j≤N b→∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))
    (hInit:∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) ε (μ₀ b))
    (h1:∀b j, j≤N b→∀l,MemLp (μ₀ b j l) 1 volume)
    (hTop:∀b j, j≤N b→∀l,MemLp (μ₀ b j l) ⊤ volume)
    (hpos:∀b j, j≤N b→∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ b j l y)
    (hmass:∀b j, j≤N b→∀l,(∫y:Plane,μ₀ b j l y)=1)
    (s:ℝ) (ht:∀b,time 0 (Scales.tau q L k) s∈Icc (0:ℝ) (H b)) (Z:Fin 2→Plane)
    (hcarrier:∀b j, j≤N b→∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z b+(Scales.R L j:Plane)) (δ*Scales.R L j)→
        μ b j l (time 0 (Scales.tau q L k) s) y=0)
    (hSep:∀b,∀l∈Finset.univ.erase i,ellC≤
      ‖center (μ b k i (time 0 (Scales.tau q L k) s))-
        center (μ b k l (time 0 (Scales.tau q L k) s))‖)
    (hCompCarrier:∀b,∀l∈Finset.univ.erase i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (center (μ b k l (time 0 (Scales.tau q L k) s))) sC→
        μ b k l (time 0 (Scales.tau q L k) s) y=0)
 : Bounds q L R k n N i ε μ s :=by
  dsimp only [Bounds]
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let t:=time 0 τ s
  let bp:=fun a u=>center (μ a k i u)
  let low:=fun a:Fin 2=>HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ a j l t)
  let mid:=fun a:Fin 2=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) n
  let tail:=fun a:Fin 2=>HierarchyNormalizedRemoteSplit.upper q L (N a) n ε (μ a) t
  let Vp:=fun a u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u)
  let F:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1) t
  let A:=fun w=>fderiv ℝ (low 0) (bp 0 t+w)-fderiv ℝ (low 1) (bp 1 t+w)
  let B:=fun w=>fderiv ℝ (mid 0) (bp 0 t+w)-fderiv ℝ (mid 1) (bp 1 t+w)
  let C:=fun a w=>fderiv ℝ (tail a) (bp a t+w)
  let m:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*R))
  have hd:0<d:=Scales.d_pos q L k
  have hτ:0<τ:=Scales.tau_pos q L k
  have hr:0<d*R:=mul_pos hd hR
  have hBase:=HierarchyNonselfGradientSplitC1.at_time hL hδ hδmax hr.le hrMacro hComp hkn
    N hnN i ε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass s ht Z
    hcarrier hSep hCompCarrier (0:Plane) (by simp only [norm_zero]; positivity)
  have hkN (a:Fin 2):k≤N a:=(Nat.le_of_lt hkn).trans (hnN a)
  have hC1 (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow a) (htr a j hj l) (h1 a j hj l) t (ht a)).1
  have hMacro (a:Fin 2) (x:Plane) (hx:x∈Metric.closedBall (bp a t) (d*R)):
      x∈Metric.closedBall (Z a+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hx':‖x-bp a t‖≤d*R:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have hb':‖bp a t-(Z a+(Scales.R L k:Plane))‖≤δ*Scales.R L k:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using (hBase.1 a k (hkN a) i).2
    calc
      _≤‖x-bp a t‖+‖bp a t-(Z a+(Scales.R L k:Plane))‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤d*R+δ*Scales.R L k:=add_le_add hx' hb'
      _≤δ*Scales.R L k+δ*Scales.R L k:=add_le_add hrMacro le_rfl
      _=2*δ*Scales.R L k:=by ring
  have hTag (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4) (hjl:j≠k∨l≠i):
      (∀x∈Metric.closedBall (bp a t) (d*R),
        Integrable (fun y:Plane=>μ a j l t y • kernel (x-y)) volume ∧
        Integrable (fun y:Plane=>μ a j l t y • KernelGradient.gradient (x-y)) volume ∧
        DifferentiableAt ℝ (canonicalVelocity (μ a j l t)) x) ∧
      ContinuousOn (fderiv ℝ (canonicalVelocity (μ a j l t))) (Metric.closedBall (bp a t) (d*R)):=by
    by_cases hjk:j=k
    · subst j
      have hli:l≠i:=hjl.resolve_left (not_not.mpr rfl)
      have hl:l∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨hli,Finset.mem_univ _⟩
      apply gradient_on_ball (hC1 a k hj l) (hCompCarrier a l hl)
      intro x hx y hy hxy
      have hxy':x=y:=sub_eq_zero.mp hxy
      have hx':‖bp a t-x‖≤d*R:=by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hx
      have hy':‖y-center (μ a k l t)‖≤sC:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
      have hh:(ellC:ℝ)≤d*R+sC:=by
        calc
          _≤‖bp a t-center (μ a k l t)‖:=hSep a l hl
          _≤‖bp a t-x‖+‖x-center (μ a k l t)‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
          _≤d*R+sC:=add_le_add hx' (by simpa only [hxy'] using hy')
      exact (not_le_of_gt hComp) hh
    · apply gradient_on_ball (hC1 a j hj l) (hcarrier a j hj l)
      intro x hx y hy hxy
      have hh:=StoppedHierarchySeparation.ball_gap hL hδ hδmax (Ne.symm hjk) (Z a) x y (hMacro a x hx) hy
      have hpos:0<max (Scales.R L k) (Scales.R L j)/2:=
        half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _))
      exact (norm_pos_iff.mp (hpos.trans_le hh)) hxy
  have hPartial (a:Fin 2) (S:Finset ℕ) (J:Finset (Fin 4))
      (hS:∀j∈S,j≤N a ∧ j≠k) (hJ:∀l∈J,l≠i):
      let P:=fun y:Plane=>(∑j∈S,HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) j y)+
        ∑l∈J,(Scales.Gamma q L k*ε l) • canonicalVelocity (μ a k l t) y
      (∀x∈Metric.closedBall (bp a t) (d*R),DifferentiableAt ℝ P x) ∧
        ContinuousOn (fderiv ℝ P) (Metric.closedBall (bp a t) (d*R)):=by
    dsimp only
    let DP:=fun x:Plane=>(∑j∈S,∑l:Fin 4,(Scales.Gamma q L j*ε l) • fderiv ℝ (canonicalVelocity (μ a j l t)) x)+
      ∑l∈J,(Scales.Gamma q L k*ε l) • fderiv ℝ (canonicalVelocity (μ a k l t)) x
    have hJet (x:Plane) (hx:x∈Metric.closedBall (bp a t) (d*R)):
        HasFDerivAt (fun y:Plane=>(∑j∈S,HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) j y)+
          ∑l∈J,(Scales.Gamma q L k*ε l) • canonicalVelocity (μ a k l t) y) (DP x) x:=by
      apply HasFDerivAt.add
      · apply HasFDerivAt.fun_sum
        intro j hj
        apply HasFDerivAt.fun_sum
        intro l _
        exact ((hTag a j (hS j hj).1 l (Or.inl (hS j hj).2)).1 x hx).2.2.hasFDerivAt.fun_const_smul _
      · apply HasFDerivAt.fun_sum
        intro l hl
        exact ((hTag a k (hkN a) l (Or.inr (hJ l hl))).1 x hx).2.2.hasFDerivAt.fun_const_smul _
    have hDC:ContinuousOn DP (Metric.closedBall (bp a t) (d*R)):=by
      apply ContinuousOn.add
      · apply continuousOn_finsetSum
        intro j hj
        apply continuousOn_finsetSum
        intro l _
        exact (hTag a j (hS j hj).1 l (Or.inl (hS j hj).2)).2.fun_const_smul _
      · apply continuousOn_finsetSum
        intro l hl
        exact (hTag a k (hkN a) l (Or.inr (hJ l hl))).2.fun_const_smul _
    exact ⟨fun x hx=>(hJet x hx).differentiableAt,hDC.congr (fun x hx=>(hJet x hx).fderiv)⟩
  have hn:n-1+1=n:=Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hkn))
  have hLow (a:Fin 2):(∀x∈Metric.closedBall (bp a t) (d*R),DifferentiableAt ℝ (low a) x) ∧
      ContinuousOn (fderiv ℝ (low a)) (Metric.closedBall (bp a t) (d*R)):=by
    have hh:=hPartial a ((Finset.range n).erase k) (Finset.univ.erase i)
      (fun j hj=>⟨(Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)).trans (hnN a),
        (Finset.mem_erase.mp hj).1⟩) (fun l hl=>(Finset.mem_erase.mp hl).1)
    have he:low a=(fun y:Plane=>(∑j∈(Finset.range n).erase k,
        HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) j y)+
        ∑l∈Finset.univ.erase i,(Scales.Gamma q L k*ε l) • canonicalVelocity (μ a k l t) y):=by
      funext y
      change (∑j∈(Finset.range (n-1+1)).erase k,_) + _ = _
      rw [hn]
      rfl
    rw [he]
    exact hh
  have hMid (a:Fin 2):(∀x∈Metric.closedBall (bp a t) (d*R),DifferentiableAt ℝ (mid a) x) ∧
      ContinuousOn (fderiv ℝ (mid a)) (Metric.closedBall (bp a t) (d*R)):=by
    have hh:=hPartial a {n} ∅ (fun j hj=>by
      have he:j=n:=Finset.mem_singleton.mp hj
      subst j
      exact ⟨hnN a,Ne.symm hkn.ne⟩) (fun l hl=>False.elim (Finset.notMem_empty l hl))
    simpa only [Finset.sum_singleton,Finset.sum_empty,add_zero,mid] using hh
  have hTail (a:Fin 2):(∀x∈Metric.closedBall (bp a t) (d*R),DifferentiableAt ℝ (tail a) x) ∧
      ContinuousOn (fderiv ℝ (tail a)) (Metric.closedBall (bp a t) (d*R)):=by
    have hh:=hPartial a (Finset.Ico (n+1) (N a+1)) ∅
      (fun j hj=>⟨Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2,
        Ne.symm (Nat.ne_of_lt (hkn.trans (Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1)))⟩)
      (fun l hl=>False.elim (Finset.notMem_empty l hl))
    have he:tail a=(fun y:Plane=>∑j∈Finset.Ico (n+1) (N a+1),
        HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) j y):=rfl
    rw [he]
    simpa only [Finset.sum_empty,add_zero] using hh
  have hShift (a:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) (d*R)):
      bp a t+w∈Metric.closedBall (bp a t) (d*R):=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hw
  have hAC:ContinuousOn A (Metric.closedBall (0:Plane) (d*R)):=
    ((hLow 0).2.comp (continuousOn_const.add continuousOn_id) (hShift 0)).sub
      ((hLow 1).2.comp (continuousOn_const.add continuousOn_id) (hShift 1))
  have hBC:ContinuousOn B (Metric.closedBall (0:Plane) (d*R)):=
    ((hMid 0).2.comp (continuousOn_const.add continuousOn_id) (hShift 0)).sub
      ((hMid 1).2.comp (continuousOn_const.add continuousOn_id) (hShift 1))
  have hCC (a:Fin 2):ContinuousOn (C a) (Metric.closedBall (0:Plane) (d*R)):=
    (hTail a).2.comp (continuousOn_const.add continuousOn_id) (hShift a)
  have hAI:=CompactBallEssentialNorm.memLp_top_ball hr hAC
  have hBI:=CompactBallEssentialNorm.memLp_top_ball hr hBC
  have hCI (a:Fin 2):=CompactBallEssentialNorm.memLp_top_ball hr (hCC a)
  have hFD (a:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) (d*R)):
      fderiv ℝ (Vp a t) (bp a t+w)=fderiv ℝ (low a) (bp a t+w)+
        fderiv ℝ (mid a) (bp a t+w)+fderiv ℝ (tail a) (bp a t+w):=by
    have hh:=(((hLow a).1 _ (hShift a w hw)).hasFDerivAt.add
      ((hMid a).1 _ (hShift a w hw)).hasFDerivAt).add ((hTail a).1 _ (hShift a w hw)).hasFDerivAt
    have he:Vp a t=low a+mid a+tail a:=by
      funext y
      exact HierarchyNonselfGradientSplitC1.nonself_split q L hkn (hnN a) i ε (μ a) t y
    rw [he]
    exact hh.fderiv
  have hEq:F=ᵐ[m] A+B+(C 0-C 1):=by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    have hClosed:=Metric.ball_subset_closedBall hw
    change fderiv ℝ (Vp 0 t) (bp 0 t+w)-fderiv ℝ (Vp 1 t) (bp 1 t+w)=_
    rw [hFD 0 w hClosed,hFD 1 w hClosed,←sub_add_sub_comm,←sub_add_sub_comm]
    rfl
  have hRaw:eLpNorm F ⊤ m≤eLpNorm A ⊤ m+eLpNorm B ⊤ m+
      (eLpNorm (C 0) ⊤ m+eLpNorm (C 1) ⊤ m):=by
    rw [eLpNorm_congr_ae hEq]
    exact (eLpNorm_add_le (hAI.add hBI).aestronglyMeasurable
      ((hCI 0).sub (hCI 1)).aestronglyMeasurable (by simp)).trans
      (add_le_add (eLpNorm_add_le hAI.aestronglyMeasurable hBI.aestronglyMeasurable (by simp))
        (eLpNorm_sub_le (hCI 0).aestronglyMeasurable (hCI 1).aestronglyMeasurable (by simp)))
  have hScaling:=HierarchyNonselfGradientNormScalingC1.at_time hL hδ hδmax hR hrMacro hComp hkn
    N hnN i ε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass s ht Z hcarrier hSep hCompCarrier
  rcases hScaling with ⟨_,_,_,_,_,hPF,_,hFfin,_,_,hScale⟩
  have hReal:(eLpNorm F ⊤ m).toReal≤(eLpNorm A ⊤ m).toReal+(eLpNorm B ⊤ m).toReal+
      ((eLpNorm (C 0) ⊤ m).toReal+(eLpNorm (C 1) ⊤ m).toReal):=by
    have hSumAB:(eLpNorm A ⊤ m+eLpNorm B ⊤ m)≠⊤:=ENNReal.add_ne_top.mpr ⟨hAI.2.ne,hBI.2.ne⟩
    have hSumC:(eLpNorm (C 0) ⊤ m+eLpNorm (C 1) ⊤ m)≠⊤:=
      ENNReal.add_ne_top.mpr ⟨(hCI 0).2.ne,(hCI 1).2.ne⟩
    have hh:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSumAB,hSumC⟩) hRaw
    rw [ENNReal.toReal_add hSumAB hSumC] at hh
    rw [ENNReal.toReal_add hAI.2.ne hBI.2.ne] at hh
    rw [ENNReal.toReal_add (hCI 0).2.ne (hCI 1).2.ne] at hh
    exact hh
  refine ⟨hAC,hBC,hCC,hAI,hBI,hCI,hFfin,hAI.2,hBI.2,fun a=>(hCI a).2,hRaw,?_⟩
  rw [hScale]
  exact mul_le_mul_of_nonneg_left hReal hτ.le

end EulerLean.Patch.HierarchyNonselfGradientNormSplitC1
