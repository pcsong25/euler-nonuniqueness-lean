import EulerLean.Patch.HierarchyMeanPointRemainderAbsoluteC1
import EulerLean.Patch.HierarchyNthSourceGradientClock

/-!
# Actual two-history mean point remainder with one uniform lower gap

Source printed49--51: absolute finite-patch remainders are used only at
the fine index. Each original history retains its own horizon, cutoff,
actual separation and support geometry. The common positive lower gap
enlarges a PROVED coefficient after actual variance nonnegativity; no
concentration allowance, graph, assigned jet, phase or tail merger is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMeanPointRemainderDifferenceC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

private theorem coefficient_le {c s:ℝ} (hc:0<c) (hcs:c≤s):
    HierarchyCentroidAverage.hessianConstant s/4+12/s^3≤
      HierarchyCentroidAverage.hessianConstant c/4+12/c^3:=by
  have hs:0<s:=hc.trans_le hcs
  have h2:512/s^2≤512/c^2:=div_le_div_of_nonneg_left (by norm_num)
    (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hcs 2)
  have h16:(16:ℝ)/s≤16/c:=div_le_div_of_nonneg_left (by norm_num) hc hcs
  have hH:HierarchyCentroidAverage.hessianConstant s≤HierarchyCentroidAverage.hessianConstant c:=by
    dsimp only [HierarchyCentroidAverage.hessianConstant]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h16 2) (sq_nonneg _)
        (by positivity)) (by positivity)
  exact add_le_add (div_le_div_of_nonneg_right hH (by norm_num))
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hc 3) (pow_le_pow_left₀ hc.le hcs 3))

theorem at_time {q L δ cGap:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδmax:δ≤1/64) (hMargin:Scales.h L/2≤δ)
    (hc:0<cGap) (σ:Fin 2→ℝ) (hσ:∀h,cGap≤σ h) (hσhi:∀h,σ h≤1)
    {m:ℕ} {N:Fin 2→ℕ} (hmN:∀h,m≤N h) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h j,j≤N h→∀i,Flow.ExactTransportOn (H h) (μ h j i) (μ₀ h j i) (X h))
    (h1:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) 1 volume)
    (hTop:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) ⊤ volume)
    (hpos:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ h j i x)
    (hmass:∀h j,j≤N h→∀i,(∫x:Plane,μ₀ h j i x)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ h j i t x=0)
    (hsep:∀h,∀i l:Fin 4,l≠i→σ h*Scales.d q L m≤‖center (μ h m i t)-center (μ h m l t)‖)
    (hLocal:∀h,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ h m i t)) (σ h*Scales.d q L m/32)→μ h m i t x=0):
    let d:=Scales.d q L m
    let τ:=Scales.tau q L m
    let b:=fun h i=>center (μ h m i t)
    let Γ:=fun l=>Scales.Gamma q L m*ε l
    let W:=fun h i=>HierarchyVelocitySplitting.nonself q L (N h) m i ε (fun j l=>μ h j l t)
    let F:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) m ε (fun j l=>μ h j l t)
    let point:=fun h i=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i-b h l)
    let obs:=fun h i=>(∫x:Plane,μ h m i t x • W h i x)-W h i (b h i)
    let Q:=fun h i l=>canonicalVelocity (fun y=>Γ l*μ h m l t y) (b h i)-
      (Γ l) • kernel (b h i-b h l)
    let r:=fun h i=>(∫x:Plane,μ h m i t x • W h i x)-(F h (b h i)+point h i)
    let Rmean:=fun h=>SourceRigidResidual.mean (r h)
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L m
      (fun i=>μ 0 m i t) (fun i=>μ 1 m i t)
    let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    (∀h i,Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun x:Plane=>μ h m i t x • W h i x) volume ∧
      Integrable (fun x:Plane=>μ h m i t x*‖x-b h i‖^2) volume) ∧
    (∀h i,r h i=obs h i+∑l∈Finset.univ.erase i,Q h i l) ∧ 0≤V ∧
    ∀k:ℕ,(τ/Scales.R L k)*‖Rmean 0-Rmean 1‖≤Cgap*(Scales.eta q L m)^2*(d/Scales.R L k)*V:=by
  dsimp only
  let d:=Scales.d q L m
  let τ:=Scales.tau q L m
  let b:=fun h i=>center (μ h m i t)
  let W:=fun h i=>HierarchyVelocitySplitting.nonself q L (N h) m i ε (fun j l=>μ h j l t)
  let F:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) m ε (fun j l=>μ h j l t)
  let point:=fun h i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L m*ε l) • kernel (b h i-b h l)
  let r:=fun h i=>(∫x:Plane,μ h m i t x • W h i x)-(F h (b h i)+point h i)
  let Rmean:=fun h=>SourceRigidResidual.mean (r h)
  let Vh:=fun h=>(∑i:Fin 4,variance (μ h m i t))/(Scales.a q L m)^2
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L m
    (fun i=>μ 0 m i t) (fun i=>μ 1 m i t)
  let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  have hδ:0≤δ:=((div_pos (Scales.h_pos L) (by norm_num:0<(2:ℝ))).le.trans hMargin)
  have hM (h:Fin 2):Scales.h L*σ h/4≤δ:=by
    calc
      _≤Scales.h L*1/4:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hσhi h) (Scales.h_pos L).le) (by norm_num)
      _≤Scales.h L/2:=by linarith only [(Scales.h_pos L).le]
      _≤δ:=hMargin
  have hData (h:Fin 2):=HierarchyMeanPointRemainderAbsoluteC1.at_time hq hL hScale hδ hδmax
    (hc.trans_le (hσ h)) (hσhi h) (hM h) (hmN h) ε hε (hflow h) (μ h) (μ₀ h)
    (htr h) (h1 h) (hTop h) (hpos h) (hmass h) t (ht h) (Z h) (hcarrier h) (hsep h) (hLocal h)
  have hV:V=Vh 0+Vh 1:=by dsimp only [V,Vh,HierarchyNthSourceGradientClock.varianceFactor];rw [add_div]
  refine ⟨fun h i=>(hData h).1 i,fun h i=>(hData h).2.1 i,?_,?_⟩
  · change 0≤V
    rw [hV]
    exact add_nonneg (hData 0).2.2.1 (hData 1).2.2.1
  · intro k
    let B:=Cgap*(Scales.eta q L m)^2*(d/Scales.R L k)
    have hBound (h:Fin 2):(τ/Scales.R L k)*‖Rmean h‖≤B*Vh h:=by
      have hh:=(hData h).2.2.2.2 k
      apply hh.trans
      change (HierarchyCentroidAverage.hessianConstant (σ h)/4+12/(σ h)^3)*
        (Scales.eta q L m)^2*(d/Scales.R L k)*Vh h≤B*Vh h
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (coefficient_le hc (hσ h)) (sq_nonneg _))
          (div_pos (Scales.d_pos q L m) (Scales.R_pos L k)).le) (hData h).2.2.1
    change (τ/Scales.R L k)*‖Rmean 0-Rmean 1‖≤B*V
    calc
      _≤(τ/Scales.R L k)*(‖Rmean 0‖+‖Rmean 1‖):=mul_le_mul_of_nonneg_left
        (norm_sub_le _ _) (div_pos (Scales.tau_pos q L m) (Scales.R_pos L k)).le
      _=(τ/Scales.R L k)*‖Rmean 0‖+(τ/Scales.R L k)*‖Rmean 1‖:=mul_add _ _ _
      _≤B*Vh 0+B*Vh 1:=add_le_add (hBound 0) (hBound 1)
      _=B*V:=by rw [hV,mul_add]

end EulerLean.Patch.HierarchyMeanPointRemainderDifferenceC1
