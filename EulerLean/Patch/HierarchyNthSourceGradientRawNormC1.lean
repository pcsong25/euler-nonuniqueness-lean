import EulerLean.Patch.HierarchyNonselfGradientNormSplitC1
import EulerLean.Patch.HierarchyNthSourceGradientClock
import EulerLean.Euler.IntervalFlowRestriction

/-!
# The actual nth-source raw gradient norm on its original clock

Source PDF pp.47--48, the nth-source row following (5.13). The actual
signed four-tag configuration uses strengths (+,+,-,-). Original total
and tag transports and honest CURRENT geometry derive both observed
first moments and all original K/DK/D2K rows, actual derivatives and
whole-neighborhood gradient identities on the ENTIRE receiver ball.

The two original histories are restricted to their common query time,
including query zero. The SAME offset cancels exactly from P. The raw
MemLp-top membership and finiteness precede the raw essential-norm bound
and its real conversion. The physical query is tau_k*s, the receiver
radius d_k*R, and the coefficient weight is the original tau_n. No age,
phase or observing clock is changed. No variance cap, relative envelope,
temporal integrability, graph matching or tail estimate is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceGradientRawNormC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic SourceNormalizationJetsC1
open Vortex.ConfigurationField
open scoped ENNReal Topology

/-- OUTPUT only: literal nth field, actual jets and raw/real norms. -/
def Bounds (q L R:ℝ) (k n:ℕ) (i:Fin 4)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (s:ℝ) :Prop :=
  let t:=time 0 (Scales.tau q L k) s
  let b:=fun a=>center (μ a k i t)
  let ρ:=fun a l=>μ a n l t
  let mid:=fun a=>HierarchyVelocitySplitting.configuration q L strength (fun _ l=>ρ a l) n
  let B:=fun w=>fderiv ℝ (mid 0) (b 0+w)-fderiv ℝ (mid 1) (b 1+w)
  let r:=Scales.d q L k*R
  let m:Measure Plane:=volume.restrict (Metric.ball (0:Plane) r)
  let AN:=eLpNorm B ⊤ m
  let rhs:=256*Scales.tau q L n*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0) (b 1)+
    16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
    1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  (∀a,Integrable (fun y:Plane=>μ a k i t y • y) volume) ∧
    (∀w∈Metric.closedBall (0:Plane) r,
      HierarchyNthSourceJetComparison.Comparison q L n k (ρ 0) (ρ 1) (b 0+w) (b 1+w)) ∧
    ContinuousOn B (Metric.closedBall (0:Plane) r) ∧
    MemLp B ⊤ m ∧ AN<⊤ ∧
    (∀w∈Metric.closedBall (0:Plane) r,Scales.tau q L n*‖B w‖≤rhs) ∧
    AN≤ENNReal.ofReal (rhs/Scales.tau q L n) ∧
    Scales.tau q L n*AN.toReal≤rhs

theorem at_time {q L δ R sC ellC:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ)
    (hδmax:δ≤1/64) {k n:ℕ} (hR:0<R) (hrMacro:Scales.d q L k*R≤δ*Scales.R L k)
    (hComp:Scales.d q L k*R+sC<ellC) (hkn:k<n) (N:Fin 2→ℕ) (hnN:∀b,n≤N b)
    (i:Fin 4)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {Ω₀:Fin 2→Plane→ℝ}
    {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))
    (hΩtr:∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))
    (hΩ1:∀b,MemLp (Ω₀ b) 1 volume) (hΩTop:∀b,MemLp (Ω₀ b) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀b j, j≤N b→∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))
    (hInit:∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) Vortex.ConfigurationField.strength (μ₀ b))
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
 : Bounds q L R k n i μ s :=by
  dsimp only [Bounds]
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let t:=time 0 τ s
  let b:=fun a:Fin 2=>center (μ a k i t)
  let ρ:=fun a:Fin 2=>fun l:Fin 4=>μ a n l t
  let mid:=fun a:Fin 2=>HierarchyVelocitySplitting.configuration q L strength (fun _ l=>ρ a l) n
  let B:=fun w:Plane=>fderiv ℝ (mid 0) (b 0+w)-fderiv ℝ (mid 1) (b 1+w)
  let r:=d*R
  let m:Measure Plane:=volume.restrict (Metric.ball (0:Plane) r)
  let rhs:=256*τn*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0) (b 1)+
    16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
    1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  have hd:0<d:=Scales.d_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have hr:0<r:=mul_pos hd hR
  have hδpos:0<δ:= (mul_pos_iff_of_pos_right (Scales.R_pos L k)).mp (hr.trans_le hrMacro)
  have hkN (a:Fin 2):k≤N a:=(Nat.le_of_lt hkn).trans (hnN a)
  have hCent (a:Fin 2):Integrable (fun y:Plane=>μ a k i t y • y) volume ∧
      b a∈Metric.closedBall (Z a+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
    have hC1:MemLp (μ a k i t) 1 volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow a) (htr a k (hkN a) i) (h1 a k (hkN a) i) t (ht a)).1
    have hCTop:MemLp (μ a k i t) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow a) (htr a k (hkN a) i) (hTop a k (hkN a) i) t (ht a)).1
    have hP:=ActiveTransportTransfer.properties_of_original_transport
      ((hflow a).inverse_at t (ht a)) (htr a k (hkN a) i t (ht a))
      (memLp_one_iff_integrable.mp (h1 a k (hkN a) i)) (hpos a k (hkN a) i)
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall hC1 hCTop hP.2.1
      (hP.2.2.trans (hmass a k (hkN a) i))
      (mul_nonneg hδ (Scales.R_pos L k).le) (hcarrier a k (hkN a) i)
    exact ⟨hh.1,hh.2.2⟩
  have hNorm:=HierarchyNonselfGradientNormSplitC1.at_time hL hδ hδmax hR hrMacro hComp hkn
    N hnN i strength hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass s ht Z
    hcarrier hSep hCompCarrier
  have hBC:ContinuousOn B (Metric.closedBall (0:Plane) r):=hNorm.2.1
  have hBI:MemLp B ⊤ m:=hNorm.2.2.2.2.1
  have hBF:eLpNorm B ⊤ m<⊤:=hBI.2
  have hMacro (a:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      b a+w∈Metric.closedBall (Z a+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hw':‖w‖≤r:=by simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hw
    have hb':‖b a-(Z a+(Scales.R L k:Plane))‖≤δ*Scales.R L k:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using (hCent a).2
    calc
      _=‖(b a-(Z a+(Scales.R L k:Plane)))+w‖:=by rw [sub_add_eq_add_sub]
      _≤‖b a-(Z a+(Scales.R L k:Plane))‖+‖w‖:=norm_add_le _ _
      _≤δ*Scales.R L k+r:=add_le_add hb' hw'
      _≤δ*Scales.R L k+δ*Scales.R L k:=add_le_add le_rfl hrMacro
      _=2*δ*Scales.R L k:=by ring
  have hPointData (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      HierarchyNthSourceJetComparison.Comparison q L n k (ρ 0) (ρ 1) (b 0+w) (b 1+w) ∧
        τn*‖B w‖≤rhs:=by
    have hh:=HierarchyNthSourceGradientClock.at_time hq hL hScale hδpos hδmax hkn
      (fun a=>(hflow a).restrict (ht a).1 (ht a).2)
      (fun a l=>μ a n l) (fun a l=>μ₀ a n l)
      (fun a l=>(htr a n (hnN a) l).restrict (ht a).2)
      (fun a l=>h1 a n (hnN a) l) (fun a l=>hTop a n (hnN a) l)
      (fun a l=>hpos a n (hnN a) l) (fun a l=>hmass a n (hnN a) l)
      t ⟨(ht 0).1,le_rfl⟩ Z (fun a=>b a+w)
      (fun a l=>hcarrier a n (hnN a) l) (fun a=>hMacro a w hw)
    have hP:HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0+w) (b 1+w)=
        HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0) (b 1):=by
      dsimp only [HierarchyNthSourceGradientClock.positionDifference]
      rw [add_sub_right_comm (b 0) w _,add_sub_right_comm (b 1) w _,add_sub_add_right_eq_sub]
    have hh2:=hh.2
    change τn*‖B w‖≤256*τn*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0+w) (b 1+w)+
      16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
      1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1) at hh2
    exact ⟨hh.1,by simpa only [hP] using hh2⟩
  have hPoint (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):τn*‖B w‖≤rhs:=(hPointData w hw).2
  have hRaw:eLpNorm B ⊤ m≤ENNReal.ofReal (rhs/τn):=by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    exact (le_div_iff₀ hτn).mpr (by simpa only [mul_comm] using hPoint w (Metric.ball_subset_closedBall hw))
  have hRhs:0≤rhs:=(mul_nonneg hτn.le (norm_nonneg (B 0))).trans
    (hPoint 0 (by simpa only [Metric.mem_closedBall,dist_self] using hr.le))
  have hReal:τn*(eLpNorm B ⊤ m).toReal≤rhs:=by
    have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
    rw [ENNReal.toReal_ofReal (div_nonneg hRhs hτn.le)] at hh
    calc
      _≤τn*(rhs/τn):=mul_le_mul_of_nonneg_left hh hτn.le
      _=rhs:=mul_div_cancel₀ _ hτn.ne'
  exact ⟨fun a=>(hCent a).1,fun w hw=>(hPointData w hw).1,hBC,hBI,hBF,hPoint,hRaw,hReal⟩

end EulerLean.Patch.HierarchyNthSourceGradientRawNormC1
