import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Patch.NonselfCentroidBallSpatial
import EulerLean.Patch.StoppedHierarchySeparation
import EulerLean.Vortex.SourceRigidResidual
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Actual unsigned means and whole receiver-segment clearance

Source PDF pp.50--51, the common larger-donor group j<k<n in (5.16).
At one ORIGINAL physical time, both canonical total flows transport the
actual unsigned tags. Current probability and weighted first integrability
precede every raw-centroid and arithmetic-mean localization, including n.
The honest macro carriers then give the mean increment bound and a pole
gap on EVERY point of the entire mean-to-mean receiver segment.

No analytic graphs, field comparison, temporal jet, extra large scale,
phase choice, pointwise density value, or relative error law is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceMeanSegmentGapC1
open Set MeasureTheory Euler
open scoped ENNReal

private theorem macro_geometry {δ Rj Rk Rn:ℝ} (hδ:0≤δ) (hδmax:δ≤1/64)
    (hj:0≤Rj) (hk:0≤Rk) (hn:0≤Rn) (hkj:Rk≤Rj/8) (hnk:Rn≤Rk)
    (Z b ck cn:Plane)
    (hb:b∈Metric.closedBall (Z+(Rj:Plane)) (δ*Rj))
    (hck:ck∈Metric.closedBall (Z+(Rk:Plane)) (δ*Rk))
    (hcn:cn∈Metric.closedBall (Z+(Rn:Plane)) (δ*Rn)):
    ‖ck-cn‖≤2*Rk ∧ ∀s∈Icc (0:ℝ) 1,Rj/2≤‖cn+s•(ck-cn)-b‖:=by
  have hδone:δ≤1:=hδmax.trans (by norm_num)
  have hRkn:‖(Z+(Rk:Plane))-(Z+(Rn:Plane))‖=Rk-Rn:=by
    rw [add_sub_add_left_eq_sub,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hnk)]
  have hdist:=dist_triangle4 ck (Z+(Rk:Plane)) (Z+(Rn:Plane)) cn
  have hck':‖ck-(Z+(Rk:Plane))‖≤δ*Rk:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hck
  have hcn':‖(Z+(Rn:Plane))-cn‖≤δ*Rn:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hcn
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,hRkn] at hdist
  have hv:‖ck-cn‖≤2*Rk:=by
    calc
      _≤δ*Rk+(Rk-Rn)+δ*Rn:=hdist.trans
        (add_le_add (add_le_add hck' le_rfl) hcn')
      _≤δ*Rk+(Rk-Rn)+Rn:=add_le_add le_rfl (mul_le_of_le_one_left hn hδone)
      _=δ*Rk+Rk:=by rw [add_assoc,sub_add_cancel]
      _≤Rk+Rk:=add_le_add (mul_le_of_le_one_left hk hδone) le_rfl
      _=2*Rk:=(two_mul _).symm
  have hrad {R:ℝ} (hR:0≤R) {x:Plane}
      (hx:x∈Metric.closedBall (Z+(R:Plane)) (δ*R)):
      ‖x-Z‖≤(1+δ)*R:=by
    have hh:=dist_triangle x (Z+(R:Plane)) Z
    have hx':dist x (Z+(R:Plane))≤δ*R:=Metric.mem_closedBall.mp hx
    have hshift:dist (Z+(R:Plane)) Z=R:=by
      rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hR]
    calc
      _≤dist x (Z+(R:Plane))+dist (Z+(R:Plane)) Z:=by
        simpa only [dist_eq_norm] using hh
      _≤δ*R+R:=add_le_add hx' (le_of_eq hshift)
      _=(1+δ)*R:=by rw [add_mul,one_mul,add_comm]
  have hckZ:ck∈Metric.closedBall Z ((1+δ)*Rk):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hrad hk hck
  have hcnZ:cn∈Metric.closedBall Z ((1+δ)*Rk):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (hrad hn hcn).trans (mul_le_mul_of_nonneg_left hnk (add_nonneg zero_le_one hδ))
  have hdonor:Rj≤δ*Rj+‖b-Z‖:=by
    have hh:=dist_triangle (Z+(Rj:Plane)) b Z
    have hb':‖(Z+(Rj:Plane))-b‖≤δ*Rj:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hb
    have hshift:dist (Z+(Rj:Plane)) Z=Rj:=by
      rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hj]
    calc
      Rj=dist (Z+(Rj:Plane)) Z:=hshift.symm
      _≤dist (Z+(Rj:Plane)) b+dist b Z:=hh
      _≤δ*Rj+‖b-Z‖:=add_le_add (by simpa only [dist_eq_norm] using hb')
        (by rw [dist_eq_norm])
  refine ⟨hv,fun s hs=>?_⟩
  have hpath:cn+s•(ck-cn)∈Metric.closedBall Z ((1+δ)*Rk):=
    (convex_closedBall Z ((1+δ)*Rk)).add_smul_sub_mem hcnZ hckZ hs
  have hpath':‖cn+s•(ck-cn)-Z‖≤(1+δ)*Rk:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hpath
  have hh:‖b-Z‖≤‖cn+s•(ck-cn)-b‖+‖cn+s•(ck-cn)-Z‖:=by
    simpa only [dist_eq_norm,norm_sub_rev b (cn+s•(ck-cn))] using
      dist_triangle b (cn+s•(ck-cn)) Z
  have hδquarter:δ*Rj≤Rj/4:=by
    calc
      _≤(1/4:ℝ)*Rj:=mul_le_mul_of_nonneg_right (hδmax.trans (by norm_num)) hj
      _=Rj/4:=by ring
  have hpathQuarter:‖cn+s•(ck-cn)-Z‖≤Rj/4:=by
    calc
      _≤(1+δ)*Rk:=hpath'
      _≤2*Rk:=mul_le_mul_of_nonneg_right
        (by simpa only [one_add_one_eq_two] using add_le_add (le_refl (1:ℝ)) hδone) hk
      _≤2*(Rj/8):=mul_le_mul_of_nonneg_left hkj (by norm_num)
      _=Rj/4:=by ring
  apply (add_le_add_iff_right (Rj/2)).mp
  calc
    Rj/2+Rj/2=Rj:=add_halves Rj
    _≤δ*Rj+‖b-Z‖:=hdonor
    _≤δ*Rj+(‖cn+s•(ck-cn)-b‖+‖cn+s•(ck-cn)-Z‖):=add_le_add le_rfl hh
    _≤Rj/4+(‖cn+s•(ck-cn)-b‖+Rj/4):=
      add_le_add hδquarter (add_le_add le_rfl hpathQuarter)
    _=‖cn+s•(ck-cn)-b‖+Rj/2:=by ring

theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {j k n:ℕ} (hjk:j<k) (hkn:k<n)
    (hη:Scales.eta q L j≤1)
    {N:Fin 2→ℕ} (hn:∀h,n≤N h) {T:Fin 2→ℝ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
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
    (∀h,‖c h k-c h n‖≤2*Scales.R L k) ∧
    (∀h s,s∈Icc (0:ℝ) 1→∀l:Fin 4,
      Scales.R L j/2≤‖c h n+s•(c h k-c h n)-b h j l‖) ∧
    4*Scales.a q L j≤Scales.R L j/2:=by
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
  have hk (h:Fin 2):k≤N h:=(Nat.le_of_lt hkn).trans (hn h)
  have hj (h:Fin 2):j≤N h:=(Nat.le_of_lt hjk).trans (hk h)
  have hkj:=StoppedHierarchySeparation.finer_radius_le_eighth hL hjk
  have hnk:=StoppedHierarchySeparation.radius_antitone
    (Scales.L_pos_of_log_eight_le hL).le (Nat.le_of_lt hkn)
  have hgeom (h:Fin 2) (l:Fin 4):=macro_geometry hδ hδmax
    (Scales.R_pos L j).le (Scales.R_pos L k).le (Scales.R_pos L n).le hkj hnk
    (Z h) (b h j l) (c h k) (c h n)
    (hCenter h j (hj h) l).2.2 (hMean h k (hk h)) (hMean h n (hn h))
  have ha:Scales.a q L j≤Scales.d q L j:=by
    exact (mul_le_mul_of_nonneg_left hη (Scales.d_pos q L j).le).trans_eq (mul_one _)
  have hd:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
    (Scales.L_pos_of_log_eight_le hL).le j
  have hh:Scales.h L≤1/8:=Scales.exp_neg_L_le_one_eighth hL
  have hhd:=mul_le_mul_of_nonneg_right hh (Scales.R_pos L j).le
  refine ⟨fun h m hm i=>⟨hcur1 h m hm i,hcurTop h m hm i,(hProb h m hm i).2.1,
    hMass h m hm i,(hCenter h m hm i).1,(hCenter h m hm i).2.2⟩,hMean,
    fun h=>(hgeom h 0).1,fun h s hs l=>(hgeom h l).2 s hs,?_⟩
  linarith

end EulerLean.Patch.HierarchySourceMeanSegmentGapC1
