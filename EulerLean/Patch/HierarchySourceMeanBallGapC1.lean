import EulerLean.Patch.HierarchySourceMeanSegmentGapC1

/-!
# Actual whole centered mean-ball clearance to every other source

Source printed51, observing-average restoration. Original tag transport
first derives current probabilities/weighted first moments and the actual
unsigned means, including every observed tag. Gaussian macro separation
then clears the ENTIRE closed2d receiving mean ball, BEFORE any Hessian or
proportional field estimate is used. No ball gap or current moment is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceMeanBallGapC1
open Set MeasureTheory Euler
open scoped ENNReal

private theorem ordered_gap {δ R S:ℝ} (_hδ:0≤δ) (hδmax:δ≤1/64)
    (hR:0≤R) (hS:0≤S) (hSR:S≤R/8) (Z x y:Plane)
    (hx:x∈Metric.closedBall (Z+(R:Plane)) (5*δ*R))
    (hy:y∈Metric.closedBall (Z+(S:Plane)) (5*δ*S)):
    R/2≤‖x-y‖:=by
  have hSR':S≤R:=hSR.trans (by linarith only [hR])
  have hcent:dist (Z+(R:Plane)) (Z+(S:Plane))=R-S:=by
    rw [dist_eq_norm,add_sub_add_left_eq_sub,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hSR')]
  have htri:=dist_triangle4 (Z+(R:Plane)) x y (Z+(S:Plane))
  have hx':dist (Z+(R:Plane)) x≤5*δ*R:=by
    simpa only [dist_comm] using Metric.mem_closedBall.mp hx
  have hy':dist y (Z+(S:Plane))≤5*δ*S:=Metric.mem_closedBall.mp hy
  have hsmall:5*δ≤1/8:=by linarith only [hδmax]
  have hcostR:5*δ*R≤R/8:=by
    exact (mul_le_mul_of_nonneg_right hsmall hR).trans_eq (by ring)
  have hcostS:5*δ*S≤R/8:=
    (mul_le_mul_of_nonneg_right hsmall hS).trans
      ((mul_le_mul_of_nonneg_left hSR' (by norm_num : (0:ℝ)≤1/8)).trans_eq (by ring))
  rw [hcent,dist_eq_norm x y] at htri
  have hmajor:R-S≤R/8+‖x-y‖+R/8:=htri.trans
    (add_le_add (add_le_add (hx'.trans hcostR) le_rfl) (hy'.trans hcostS))
  linarith only [hmajor,hSR,hR]

private theorem ball_gap {L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {k j:ℕ} (hkj:k≠j) (Z x y:Plane)
    (hx:x∈Metric.closedBall (Z+(Scales.R L k:Plane)) (5*δ*Scales.R L k))
    (hy:y∈Metric.closedBall (Z+(Scales.R L j:Plane)) (5*δ*Scales.R L j)):
    max (Scales.R L k) (Scales.R L j)/2≤‖x-y‖:=by
  rcases lt_or_gt_of_ne hkj with hlt|hgt
  · have hR:=StoppedHierarchySeparation.finer_radius_le_eighth hL hlt
    have hR':Scales.R L j≤Scales.R L k:=hR.trans (by
      have hr:=Scales.R_pos L k
      linarith only [hr])
    rw [max_eq_left hR']
    exact ordered_gap hδ hδmax (Scales.R_pos L k).le (Scales.R_pos L j).le hR Z x y hx hy
  · have hR:=StoppedHierarchySeparation.finer_radius_le_eighth hL hgt
    have hR':Scales.R L k≤Scales.R L j:=hR.trans (by
      have hr:=Scales.R_pos L j
      linarith only [hr])
    rw [max_eq_right hR',norm_sub_rev]
    exact ordered_gap hδ hδmax (Scales.R_pos L j).le (Scales.R_pos L k).le hR Z y x hy hx

/-- Current first moments and actual mean localization precede WHOLE-ball gaps. -/
theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (hMargin:Scales.h L/2≤δ)
    {N:Fin 2→ℕ} {T:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ}
    {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (T h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (T h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (T h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0):
    let b:Fin 2→ℕ→Fin 4→Plane:=fun h m i=>∫y:Plane,μ h m i t y • y
    let c:Fin 2→ℕ→Plane:=fun h m=>Vortex.SourceRigidResidual.mean (b h m)
    (∀h m,m≤N h→∀i,MemLp (μ h m i t) 1 volume ∧ MemLp (μ h m i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ h m i t y) ∧ (∫y:Plane,μ h m i t y)=1 ∧
      Integrable (fun y:Plane=>μ h m i t y • y) volume ∧
      b h m i∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    (∀h m,m≤N h→c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)) ∧
    ∀k j:ℕ,k≠j→(∀h,k≤N h)→(∀h,j≤N h)→∀h,∀x∈Metric.closedBall (c h k) (2*Scales.d q L k),
      (∀l:Fin 4,max (Scales.R L k) (Scales.R L j)/2≤‖x-b h j l‖) ∧
      (∀l:Fin 4,∀ᵐy∂(volume:Measure Plane),μ h j l t y≠0→
        max (Scales.R L k) (Scales.R L j)/2≤‖x-y‖):=by
  let b:Fin 2→ℕ→Fin 4→Plane:=fun h m i=>∫y:Plane,μ h m i t y • y
  let c:Fin 2→ℕ→Plane:=fun h m=>Vortex.SourceRigidResidual.mean (b h m)
  have hcur1 (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):MemLp (μ h m i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h m hm i) (h1 h m hm i) t (ht h)).1
  have hcurTop (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):MemLp (μ h m i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h m hm i) (hTop h m hm i) t (ht h)).1
  have hProb (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport
      ((hflow h).inverse_at t (ht h)) (htr h m hm i t (ht h))
      (memLp_one_iff_integrable.mp (h1 h m hm i)) (hpos h m hm i)
  have hMass (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):
      (∫y:Plane,μ h m i t y)=1:=(hProb h m hm i).2.2.trans (hmass h m hm i)
  have hCenter (h:Fin 2) (m:ℕ) (hm:m≤N h) (i:Fin 4):=
    SourceProbabilityCentroidBall.centroid_mem_closedBall (hcur1 h m hm i) (hcurTop h m hm i)
      (hProb h m hm i).2.1 (hMass h m hm i)
      (mul_nonneg hδ (Scales.R_pos L m).le) (hcarrier h m hm i)
  have hMean (h:Fin 2) (m:ℕ) (hm:m≤N h):
      c h m∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m):=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (b h m) (fun i=>(hCenter h m hm i).2.2)
  have hMacro {h:Fin 2} {m:ℕ} {x:Plane}
      (hx:x∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)):
      x∈Metric.closedBall (Z h+(Scales.R L m:Plane)) (5*δ*Scales.R L m):=
    Metric.closedBall_subset_closedBall (by
      have hh:=mul_nonneg hδ (Scales.R_pos L m).le
      nlinarith only [hh]) hx
  refine ⟨fun h m hm i=>⟨hcur1 h m hm i,hcurTop h m hm i,(hProb h m hm i).2.1,
    hMass h m hm i,(hCenter h m hm i).1,(hCenter h m hm i).2.2⟩,hMean,?_⟩
  intro k j hkj hk hj h x hx
  have hd:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
    (Scales.L_pos_of_log_eight_le hL).le k
  have hr:2*Scales.d q L k≤4*δ*Scales.R L k:=by
    have hh:=mul_le_mul_of_nonneg_right hMargin (Scales.R_pos L k).le
    linarith only [hd,hh]
  have hxMacro:x∈Metric.closedBall (Z h+(Scales.R L k:Plane)) (5*δ*Scales.R L k):=by
    have hh:=dist_triangle x (c h k) (Z h+(Scales.R L k:Plane))
    have hx':dist x (c h k)≤2*Scales.d q L k:=Metric.mem_closedBall.mp hx
    have hc':dist (c h k) (Z h+(Scales.R L k:Plane))≤δ*Scales.R L k:=Metric.mem_closedBall.mp (hMean h k (hk h))
    exact Metric.mem_closedBall.mpr (by linarith only [hh,hx',hc',hr])
  refine ⟨fun l=>ball_gap hL hδ hδmax hkj (Z h) x (b h j l) hxMacro
    (hMacro (hCenter h j (hj h) l).2.2),?_⟩
  intro l
  filter_upwards [hcarrier h j (hj h) l] with y hy hn
  have hyB:y∈Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j):=by
    by_contra hout
    exact hn (hy hout)
  exact ball_gap hL hδ hδmax hkj (Z h) x y hxMacro (hMacro hyB)

end EulerLean.Patch.HierarchySourceMeanBallGapC1
