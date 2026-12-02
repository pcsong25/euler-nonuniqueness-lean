import EulerLean.Patch.HierarchyNonselfGradientSplitC1
import EulerLean.Patch.OffSourceGradientContinuity
import EulerLean.Euler.RestrictedSpatialLpScaling
import EulerLean.Foundation.CompactBallEssentialNorm
import EulerLean.Patch.TranslatedGradientDifference

/-!
# Actual query raw translated-gradient norm and original source clock

Source PDF23,27,48. SAME original canonical total/tag transports and
honest CURRENT receiver/source geometry give the actual gradient on the
ENTIRE closed physical offset ball. Both first integrabilities precede
centroid scaling. Genuine off-source operator rows and spatial FD precede
finite-gradient continuity. Constant-current strong L1 classes suffice;
there is no assumption or conclusion of joint temporal regularity.

The physical offset radius is d_k*R. Actual closed spatial continuity
proves BOTH raw MemLp-infinity memberships and finiteness before the
restricted planar dilation identifies raw norms and THEN real Delta.
The exact factor is the native tau_k>0, with physical time tau_k*s and
no resetting of age, source phase, time or circulation divisor ONE.
Temporal physical integrability/Volterra comparison remain later steps.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNonselfGradientNormScalingC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic SourceNormalizationJetsC1
open scoped ENNReal Topology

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
 :
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let t:=time 0 τ s
    let bp:=fun a u=>center (μ a k i u)
    let ν:=fun a v=>CanonicalSpatialRescaling.density d 1 (μ a k i (time 0 τ v))
    let bn:=fun a v=>center (ν a v)
    let Vp:=fun a u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u)
    let Vn:=fun a=>velocity 0 τ d (Vp a)
    let Fp:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1) t
    let Fn:=TranslatedGradientDifference.field (Vn 0) (Vn 1) (bn 0) (bn 1) s
    let Ap:=eLpNorm Fp ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) (d*R)))
    let An:=eLpNorm Fn ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) R))
    (∀a,Integrable (fun y:Plane=>μ a k i t y • y) volume ∧
      Integrable (fun y:Plane=>ν a s y • y) volume ∧ bn a s=d⁻¹ • bp a t) ∧
    (∀a y,canonicalVelocity (Ω a t) y-
      (Scales.Gamma q L k*ε i) • canonicalVelocity (μ a k i t) y=Vp a t y) ∧
    (∀a w,w∈Metric.closedBall (0:Plane) (d*R)→DifferentiableAt ℝ (Vp a t) (bp a t+w)) ∧
    ContinuousOn Fp (Metric.closedBall (0:Plane) (d*R)) ∧
    ContinuousOn Fn (Metric.closedBall (0:Plane) R) ∧
    MemLp Fp ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) (d*R))) ∧
    MemLp Fn ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) R)) ∧
    Ap<⊤ ∧ An<⊤ ∧ An=ENNReal.ofReal τ*Ap ∧
    TranslatedGradientDifference.norm R (Vn 0) (Vn 1) (bn 0) (bn 1) s=
      τ*TranslatedGradientDifference.norm (d*R) (Vp 0) (Vp 1) (bp 0) (bp 1) t :=by
  dsimp only
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let t:=time 0 τ s
  let bp:=fun a u=>center (μ a k i u)
  let ν:=fun a v=>CanonicalSpatialRescaling.density d 1 (μ a k i (time 0 τ v))
  let bn:=fun a v=>center (ν a v)
  let Vp:=fun a u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u)
  let Vn:=fun a=>velocity 0 τ d (Vp a)
  let Fp:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1) t
  let Fn:=TranslatedGradientDifference.field (Vn 0) (Vn 1) (bn 0) (bn 1) s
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
  let D:=fun a x=>
    (∑j∈(Finset.range (N a+1)).erase k,∑l:Fin 4,
      (Scales.Gamma q L j*ε l) • fderiv ℝ (canonicalVelocity (μ a j l t)) x)+
    ∑l∈Finset.univ.erase i,(Scales.Gamma q L k*ε l) • fderiv ℝ (canonicalVelocity (μ a k l t)) x
  have hJet (a:Fin 2) (x:Plane) (hx:x∈Metric.closedBall (bp a t) (d*R)):
      HasFDerivAt (Vp a t) (D a x) x:=by
    change HasFDerivAt
      ((fun y=>∑j∈(Finset.range (N a+1)).erase k,∑l:Fin 4,
        (Scales.Gamma q L j*ε l) • canonicalVelocity (μ a j l t) y)+
        (fun y=>∑l∈Finset.univ.erase i,(Scales.Gamma q L k*ε l) • canonicalVelocity (μ a k l t) y)) _ _
    apply HasFDerivAt.add
    · apply HasFDerivAt.fun_sum
      intro j hj
      have hjN:j≤N a:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      apply HasFDerivAt.fun_sum
      intro l _
      simpa only [Pi.smul_apply] using
        ((hTag a j hjN l (Or.inl (Finset.mem_erase.mp hj).1)).1 x hx).2.2.hasFDerivAt.fun_const_smul (Scales.Gamma q L j*ε l)
    · apply HasFDerivAt.fun_sum
      intro l hl
      simpa only [Pi.smul_apply] using
        ((hTag a k (hkN a) l (Or.inr (Finset.mem_erase.mp hl).1)).1 x hx).2.2.hasFDerivAt.fun_const_smul (Scales.Gamma q L k*ε l)
  have hDC (a:Fin 2):ContinuousOn (D a) (Metric.closedBall (bp a t) (d*R)):=by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro j hj
      have hjN:j≤N a:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      apply continuousOn_finsetSum
      intro l _
      simpa only [Pi.smul_apply] using
        (hTag a j hjN l (Or.inl (Finset.mem_erase.mp hj).1)).2.fun_const_smul (Scales.Gamma q L j*ε l)
    · apply continuousOn_finsetSum
      intro l hl
      simpa only [Pi.smul_apply] using
        (hTag a k (hkN a) l (Or.inr (Finset.mem_erase.mp hl).1)).2.fun_const_smul (Scales.Gamma q L k*ε l)
  have hGC (a:Fin 2):ContinuousOn (fderiv ℝ (Vp a t)) (Metric.closedBall (bp a t) (d*R)):=
    (hDC a).congr (fun x hx=>(hJet a x hx).fderiv)
  have hShift (a:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) (d*R)):
      bp a t+w∈Metric.closedBall (bp a t) (d*R):=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hw
  have hFpC:ContinuousOn Fp (Metric.closedBall (0:Plane) (d*R)):=
    ((hGC 0).comp (continuousOn_const.add continuousOn_id) (hShift 0)).sub
      ((hGC 1).comp (continuousOn_const.add continuousOn_id) (hShift 1))
  have hCenter (a:Fin 2):bn a s=d⁻¹ • bp a t:=(hBase.2.1 a).2.1
  have hEval (a:Fin 2) (z:Plane):d • (bn a s+z)=bp a t+d • z:=by
    rw [hCenter a,smul_add,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hEq:Fn=(fun z:Plane=>τ • Fp (d • z)):=by
    funext z
    have hJ (a:Fin 2):fderiv ℝ (Vn a s) (bn a s+z)=τ • fderiv ℝ (Vp a t) (bp a t+d • z):=by
      have hh:=spatialJacobian_velocity hd 0 τ (Vp a) (s,bn a s+z)
      dsimp only [MaterialStreamHessian.spatialJacobian,point,Function.uncurry] at hh
      change fderiv ℝ (Vn a s) (bn a s+z)=τ • fderiv ℝ (Vp a t) (d • (bn a s+z)) at hh
      rw [hEval a z] at hh
      exact hh
    change fderiv ℝ (Vn 0 s) (bn 0 s+z)-fderiv ℝ (Vn 1 s) (bn 1 s+z)=_
    rw [hJ 0,hJ 1,←smul_sub]
    rfl
  have hBall (z:Plane) (hz:z∈Metric.closedBall (0:Plane) R):d • z∈Metric.closedBall (0:Plane) (d*R):=by
    have hh:‖z‖≤R:=by simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hz
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero,norm_smul,Real.norm_of_nonneg hd.le] using
      mul_le_mul_of_nonneg_left hh hd.le
  have hFnC:ContinuousOn Fn (Metric.closedBall (0:Plane) R):=by
    rw [hEq]
    have hdC:ContinuousOn (fun z:Plane=>d • z) (Metric.closedBall (0:Plane) R):=
      (continuous_const_smul d).continuousOn
    exact (hFpC.comp hdC hBall).const_smul τ
  have hPF:=CompactBallEssentialNorm.memLp_top_ball hr hFpC
  have hNF:=CompactBallEssentialNorm.memLp_top_ball hR hFnC
  have hGeom:(fun z:Plane=>d • z)⁻¹' Metric.ball (0:Plane) (d*R)=Metric.ball (0:Plane) R:=by
    simpa only [smul_zero,iUnion_const] using
      (RestrictedSpatialLpScaling.preimage_iUnion_balls hd (fun _:Unit=>(0:Plane)) R)
  have hRaw:=RestrictedSpatialLpScaling.eLpNorm_top_scaled hd τ
    (Metric.ball (0:Plane) (d*R)) Fp
  rw [hGeom,abs_of_pos hτ] at hRaw
  refine ⟨fun a=>⟨(hBase.1 a k (hkN a) i).1,(hBase.2.1 a).1,hCenter a⟩,
    hBase.2.2.1,fun a w hw=>(hJet a _ (hShift a w hw)).differentiableAt,
    hFpC,hFnC,hPF,hNF,hPF.2,hNF.2,?_,?_⟩
  · change eLpNorm Fn ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) R))=
      ENNReal.ofReal τ*eLpNorm Fp ⊤ ((volume:Measure Plane).restrict (Metric.ball (0:Plane) (d*R)))
    rw [hEq]
    exact hRaw
  · change (eLpNorm Fn ⊤ _).toReal=τ*(eLpNorm Fp ⊤ _).toReal
    rw [hEq,hRaw,ENNReal.toReal_mul,ENNReal.toReal_ofReal hτ.le]

end EulerLean.Patch.HierarchyNonselfGradientNormScalingC1
