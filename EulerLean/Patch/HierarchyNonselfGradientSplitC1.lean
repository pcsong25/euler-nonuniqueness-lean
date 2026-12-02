import EulerLean.Patch.HierarchyNormalizedRemoteSplit
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.HierarchyExteriorSpatialRegularity

/-!
# Actual full nonself gradient: matched lower sources, nth source and separate tails

Source PDF27,47--48. At ONE original physical query, true total/tag
transport and INITIAL data derive current probability and both first
moments before raw-center normalization. Honest current macrocarriers
and companion clearance derive original K/DK rows and actual spatial
jets BEFORE any finite derivative identity. Only the observed TAG is
removed. The lower field retains THREE companions, the nth field ALL
FOUR tags, and the two smaller-source tails have their separate cutoffs.

The original normalized clock is tau_k; no tau_n conversion, graph or
relative envelope is assumed. This is a pointwise split/triangle bound,
not an essential-norm estimate or a relative-forcing closure. No joint
time regularity follows from this selected physical slice.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNonselfGradientSplitC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Exact finite split; the first field removes ONLY the observed tag. -/
theorem nonself_split (q L:ℝ) {k n N:ℕ} (hkn:k<n) (hnN:n≤N)
    (i:Fin 4) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ) (x:Plane) :
    HierarchyVelocitySplitting.nonself q L N k i ε (fun j l=>μ j l t) x=
      HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ j l t) x+
      HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ j l t) n x+
      HierarchyNormalizedRemoteSplit.upper q L N n ε μ t x :=by
  have hn:n-1+1=n:=Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hkn))
  have hSets:((Finset.range (N+1)).erase k).erase n=
      (Finset.range n).erase k ∪ Finset.Ico (n+1) (N+1):=by
    ext j
    simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
    constructor
    · rintro ⟨hjn,hjk,hjN⟩
      rcases lt_or_gt_of_ne hjn with hjn|hnj
      · exact Or.inl ⟨hjk,hjn⟩
      · exact Or.inr ⟨Nat.succ_le_of_lt hnj,hjN⟩
    · rintro (⟨hjk,hjn⟩|⟨hnj,hjN⟩)
      · exact ⟨Nat.ne_of_lt hjn,hjk,Nat.lt_succ_of_le ((Nat.le_of_lt hjn).trans hnN)⟩
      · have hnj':n<j:=Nat.lt_of_succ_le hnj
        exact ⟨Ne.symm (Nat.ne_of_lt hnj'),Ne.symm (Nat.ne_of_lt (hkn.trans hnj')),hjN⟩
  have hDis:Disjoint ((Finset.range n).erase k) (Finset.Ico (n+1) (N+1)):=by
    apply Finset.disjoint_left.mpr
    intro j hj ht
    have hlt:=Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    have hge:=(Finset.mem_Ico.mp ht).1
    exact (Nat.not_lt_of_ge hge) (hlt.trans (Nat.lt_succ_self n))
  have hShared:HierarchySharedVelocity.field q L N k n ε (fun j l=>μ j l t) x=
      HierarchyExteriorFiniteGradient.field q L (n-1) k ε (fun j l=>μ j l t) x+
      HierarchyNormalizedRemoteSplit.upper q L N n ε μ t x:=by
    change (∑j∈((Finset.range (N+1)).erase k).erase n,
      HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ j l t) j x)=_
    rw [hSets,Finset.sum_union hDis]
    simp only [HierarchyExteriorFiniteGradient.field,HierarchyNormalizedRemoteSplit.upper,
      HierarchyVelocitySplitting.configuration,hn]
  rw [HierarchyVelocitySplitting.nonself,
    HierarchyVelocitySplitting.exterior_split q L hnN hkn.ne,hShared,
    HierarchyVelocitySplitting.nonself]
  ac_rfl

theorem at_time {q L δ r sC ellC:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ)
    (hδmax:δ≤1/64) {k n:ℕ} (_hr:0≤r) (hrMacro:r≤δ*Scales.R L k)
    (hComp:r+sC<ellC) (hkn:k<n) (N:Fin 2→ℕ) (hnN:∀b,n≤N b)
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
    (z:Plane) (hz:‖z‖≤r/Scales.d q L k) :
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let t:=time 0 τ s
    let ν:=fun b=>CanonicalSpatialRescaling.density d 1 (μ b k i t)
    let b:=fun a=>center (μ a k i t)
    let x:=fun a=>b a+d • z
    let lower:=fun a=>HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ a j l t)
    let middle:=fun a=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) n
    let tail:=fun a=>HierarchyNormalizedRemoteSplit.upper q L (N a) n ε (μ a) t
    let V:=fun a=>velocity 0 τ d (fun u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u))
    (∀a j, j≤N a→∀l,Integrable (fun y:Plane=>μ a j l t y • y) volume ∧
      center (μ a j l t)∈Metric.closedBall (Z a+(Scales.R L j:Plane)) (δ*Scales.R L j)) ∧
    (∀a,Integrable (fun y:Plane=>ν a y • y) volume ∧
      center (ν a)=d⁻¹ • b a ∧ d • (center (ν a)+z)=x a) ∧
    (∀a y,canonicalVelocity (Ω a t) y-
      (Scales.Gamma q L k*ε i) • canonicalVelocity (μ a k i t) y=
        HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l t) y) ∧
    (∀a j, j≤N a→∀l,j≠k∨l≠i→
      Integrable (fun y:Plane=>(Scales.Gamma q L j*ε l*μ a j l t y) • kernel (x a-y)) volume ∧
      Integrable (fun y:Plane=>(Scales.Gamma q L j*ε l*μ a j l t y) • KernelGradient.gradient (x a-y)) volume ∧
      HasFDerivAt ((Scales.Gamma q L j*ε l) • canonicalVelocity (μ a j l t))
        (fderiv ℝ ((Scales.Gamma q L j*ε l) • canonicalVelocity (μ a j l t)) (x a)) (x a)) ∧
    (∀a,DifferentiableAt ℝ (lower a) (x a) ∧ DifferentiableAt ℝ (middle a) (x a) ∧
      DifferentiableAt ℝ (tail a) (x a) ∧ DifferentiableAt ℝ (V a s) (center (ν a)+z)) ∧
    fderiv ℝ (V 0 s) (center (ν 0)+z)-fderiv ℝ (V 1 s) (center (ν 1)+z)=
      τ • ((fderiv ℝ (lower 0) (x 0)-fderiv ℝ (lower 1) (x 1))+
        (fderiv ℝ (middle 0) (x 0)-fderiv ℝ (middle 1) (x 1))+
        (fderiv ℝ (tail 0) (x 0)-fderiv ℝ (tail 1) (x 1))) ∧
    ‖fderiv ℝ (V 0 s) (center (ν 0)+z)-fderiv ℝ (V 1 s) (center (ν 1)+z)‖≤
      τ*(‖fderiv ℝ (lower 0) (x 0)-fderiv ℝ (lower 1) (x 1)‖+
        ‖fderiv ℝ (middle 0) (x 0)-fderiv ℝ (middle 1) (x 1)‖+
        (‖fderiv ℝ (tail 0) (x 0)‖+‖fderiv ℝ (tail 1) (x 1)‖)) :=by
  dsimp only
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let t:=time 0 τ s
  let b:=fun a:Fin 2=>center (μ a k i t)
  let x:=fun a:Fin 2=>b a+d • z
  let lower:=fun a:Fin 2=>HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ a j l t)
  let middle:=fun a:Fin 2=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) n
  let tail:=fun a:Fin 2=>HierarchyNormalizedRemoteSplit.upper q L (N a) n ε (μ a) t
  have hkN (a:Fin 2):k≤N a:=(Nat.le_of_lt hkn).trans (hnN a)
  have hC1 (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow a) (htr a j hj l) (h1 a j hj l) t (ht a)).1
  have hCT (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow a) (htr a j hj l) (hTop a j hj l) t (ht a)).1
  have hProb (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    ((hflow a).inverse_at t (ht a)) (htr a j hj l t (ht a))
    (memLp_one_iff_integrable.mp (h1 a j hj l)) (hpos a j hj l)
  have hCenter (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4):=
    SourceProbabilityCentroidBall.centroid_mem_closedBall (hC1 a j hj l) (hCT a j hj l)
      (hProb a j hj l).2.1 ((hProb a j hj l).2.2.trans (hmass a j hj l))
      (mul_nonneg hδ (Scales.R_pos L j).le) (hcarrier a j hj l)
  have hMoment (a:Fin 2):=SourceProbabilityMoments.centroid (Scales.d_pos q L k)
    (hCT a k (hkN a) i) (hcarrier a k (hkN a) i)
  have hEval (a:Fin 2):d • (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)=x a:=by
    rw [hMoment a |>.2.2,smul_add,smul_smul,mul_inv_cancel₀ (Scales.d_pos q L k).ne',one_smul]
  have hXZ (a:Fin 2):‖x a-b a‖≤r:=by
    simpa only [x,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Scales.d_pos q L k).le,d,mul_comm] using
      (le_div_iff₀ (Scales.d_pos q L k)).mp hz
  have hxMacro (a:Fin 2):x a∈Metric.closedBall (Z a+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    calc
      _≤‖x a-b a‖+‖b a-(Z a+(Scales.R L k:Plane))‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤r+δ*Scales.R L k:=add_le_add (hXZ a) (hCenter a k (hkN a) i).2.1
      _≤δ*Scales.R L k+δ*Scales.R L k:=add_le_add hrMacro le_rfl
      _=2*δ*Scales.R L k:=by ring
  have hRows (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4) (hjl:j≠k∨l≠i) :
      Integrable (fun y:Plane=>(Scales.Gamma q L j*ε l*μ a j l t y) • kernel (x a-y)) volume ∧
      Integrable (fun y:Plane=>(Scales.Gamma q L j*ε l*μ a j l t y) • KernelGradient.gradient (x a-y)) volume ∧
      HasFDerivAt ((Scales.Gamma q L j*ε l) • canonicalVelocity (μ a j l t))
        (fderiv ℝ ((Scales.Gamma q L j*ε l) • canonicalVelocity (μ a j l t)) (x a)) (x a) :=by
    have hGap:∃g:ℝ,0<g ∧ ∀ᵐy∂(volume:Measure Plane),μ a j l t y≠0→g≤‖x a-y‖:=by
      by_cases hjk:j=k
      · subst j
        have hli:l≠i:=hjl.resolve_left (not_not.mpr rfl)
        have hl:l∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨hli,Finset.mem_univ _⟩
        refine ⟨ellC-r-sC,sub_pos.mpr ((lt_sub_iff_add_lt).mpr (by simpa only [add_comm] using hComp)),?_⟩
        filter_upwards [hCompCarrier a l hl] with y hy hactive
        have hyB:y∈Metric.closedBall (center (μ a k l t)) sC:=by
          by_contra hout
          exact hactive (hy hout)
        have hyN:‖y-center (μ a k l t)‖≤sC:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hyB
        have hTri:=norm_sub_le_norm_sub_add_norm_sub (b a) (x a) (center (μ a k l t))
        have hTri2:=norm_sub_le_norm_sub_add_norm_sub (x a) y (center (μ a k l t))
        have hXB:‖b a-x a‖≤r:=by simpa only [norm_sub_rev] using hXZ a
        have hh:ellC≤r+(‖x a-y‖+sC):=
          (hSep a l hl).trans (hTri.trans (add_le_add hXB (hTri2.trans (add_le_add le_rfl hyN))))
        apply (sub_le_iff_le_add).mpr
        apply (sub_le_iff_le_add).mpr
        convert hh using 1; ring
      · exact ⟨max (Scales.R L k) (Scales.R L j)/2,
          half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _)),
          StoppedHierarchySeparation.active_source_gap hL hδ hδmax (Ne.symm hjk) (Z a) (x a)
            (hxMacro a) (hcarrier a j hj l)⟩
    obtain ⟨g,hg,hGap⟩:=hGap
    have hh:=OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hC1 a j hj l)) aemeasurable_id hg hGap
    have hJet:=hh.2.2.const_smul (Scales.Gamma q L j*ε l)
    have hKI:=hh.1.smul (Scales.Gamma q L j*ε l)
    have hDI:=hh.2.1.smul (Scales.Gamma q L j*ε l)
    change Integrable (fun y:Plane=>(Scales.Gamma q L j*ε l) • (μ a j l t y • kernel (x a-id y))) volume at hKI
    change Integrable (fun y:Plane=>(Scales.Gamma q L j*ε l) • (μ a j l t y • KernelGradient.gradient (x a-id y))) volume at hDI
    exact ⟨by simpa only [smul_smul,id_eq] using hKI,
      by simpa only [smul_smul,id_eq] using hDI,hJet.differentiableAt.hasFDerivAt⟩
  have hDC (a:Fin 2) (j:ℕ) (hj:j≤N a) (hjk:j≠k):
      DifferentiableAt ℝ (HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ a j l t) j) (x a):=
    DifferentiableAt.fun_sum (fun l (_:l∈Finset.univ)=>(hRows a j hj l (Or.inl hjk)).2.2.differentiableAt)
  have hDL (a:Fin 2):DifferentiableAt ℝ (lower a) (x a):=by
    have hLow:DifferentiableAt ℝ
        (HierarchyExteriorFiniteGradient.field q L (n-1) k ε (fun j l=>μ a j l t)) (x a):=by
      apply DifferentiableAt.fun_sum
      intro j hj
      exact hDC a j (by
        have hh:=Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        exact (Nat.le_of_lt_succ hh).trans ((Nat.sub_le n 1).trans (hnN a)))
        (Finset.mem_erase.mp hj).1
    have hCompD:DifferentiableAt ℝ
        (fun y:Plane=>∑l∈Finset.univ.erase i,(Scales.Gamma q L k*ε l) • canonicalVelocity (μ a k l t) y) (x a):=
      DifferentiableAt.fun_sum (fun l hl=>(hRows a k (hkN a) l (Or.inr (Finset.mem_erase.mp hl).1)).2.2.differentiableAt)
    exact hLow.add hCompD
  have hDM (a:Fin 2):DifferentiableAt ℝ (middle a) (x a):=hDC a n (hnN a) hkn.ne.symm
  have hDU (a:Fin 2):DifferentiableAt ℝ (tail a) (x a):=by
    apply DifferentiableAt.fun_sum
    intro j hj
    have hh:=Finset.mem_Ico.mp hj
    exact hDC a j (Nat.le_of_lt_succ hh.2)
      (Ne.symm (Nat.ne_of_lt (hkn.trans (Nat.lt_of_succ_le hh.1))))
  have hDN (a:Fin 2):HasFDerivAt
      (HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l t))
      (fderiv ℝ (lower a) (x a)+fderiv ℝ (middle a) (x a)+fderiv ℝ (tail a) (x a)) (x a):=by
    have hh:=((hDL a).hasFDerivAt.add (hDM a).hasFDerivAt).add (hDU a).hasFDerivAt
    have hEq:HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l t)=
        lower a+middle a+tail a:=by
      funext y
      exact nonself_split q L hkn (hnN a) i ε (μ a) t y
    rw [hEq]
    exact hh
  have hDV (a:Fin 2):fderiv ℝ (velocity 0 τ d
      (fun u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u)) s)
      (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)=
      τ • (fderiv ℝ (lower a) (x a)+fderiv ℝ (middle a) (x a)+fderiv ℝ (tail a) (x a)):=by
    have hh:=spatialJacobian_velocity (Scales.d_pos q L k) 0 τ
      (fun u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u))
      (s,center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)
    dsimp only [MaterialStreamHessian.spatialJacobian,point,Function.uncurry] at hh
    change fderiv ℝ (velocity 0 τ d
        (fun u=>HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l u)) s)
        (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)=
      τ • fderiv ℝ (HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l t))
        (d • (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)) at hh
    rw [hEval a,(hDN a).fderiv] at hh
    exact hh
  refine ⟨fun a j hj l=>⟨(hCenter a j hj l).1,(hCenter a j hj l).2.2⟩,
    fun a=>⟨(hMoment a).2.1,(hMoment a).2.2,hEval a⟩,?_,hRows,?_,?_,?_⟩
  · intro a y
    have hh:=TransportedHierarchyIdentification.canonical_at q L (N a) ε
      (hflow a) (hΩtr a) (hΩ1 a) (hΩTop a) (μ a) (μ₀ a) (htr a) (hInit a) (h1 a) (hTop a) t (ht a) y
    rw [hh.2.2.2.2,HierarchyVelocitySplitting.component_split q L (hkN a) i]
    exact add_sub_cancel_left _ _
  · intro a
    refine ⟨hDL a,hDM a,hDU a,?_⟩
    have hF:HasFDerivAt
        (HierarchyVelocitySplitting.nonself q L (N a) k i ε (fun j l=>μ a j l t))
        (fderiv ℝ (lower a) (x a)+fderiv ℝ (middle a) (x a)+fderiv ℝ (tail a) (x a))
        (d • (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)):=by
      rw [hEval a]
      exact hDN a
    have hh:=(hF.comp (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)
      ((hasFDerivAt_id (center (CanonicalSpatialRescaling.density d 1 (μ a k i t))+z)).const_smul d)).const_smul (τ/d)
    exact hh.differentiableAt
  · rw [hDV 0,hDV 1,←smul_sub,←sub_add_sub_comm,←sub_add_sub_comm]
  · rw [hDV 0,hDV 1,←smul_sub,norm_smul,Real.norm_of_nonneg (Scales.tau_pos q L k).le,
      ←sub_add_sub_comm,←sub_add_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (Scales.tau_pos q L k).le
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))

end EulerLean.Patch.HierarchyNonselfGradientSplitC1
