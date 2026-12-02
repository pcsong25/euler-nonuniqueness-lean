import EulerLean.Patch.HierarchySourceMeanBallGapC1
import EulerLean.Patch.HierarchyNthSourceJetComparison
import EulerLean.Patch.CanonicalHierarchyComponent
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Fine-source derivatives on the whole actual observing mean ball

Source printed51. Genuine original transport and macro geometry clear
the ENTIRE receiving mean ball before spatial derivatives are used.
The fine source uses actual two-history probability variances, without
a graph at n. Signed component Hessians keep the original active gap.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceMeanBallDerivativesC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδmax:δ≤1/64) (hMargin:Scales.h L/2≤δ)
    {k n:ℕ} (hkn:k<n) {N:Fin 2→ℕ} (hnN:∀h,n≤N h)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ h m i y)
    (hmass:∀h m,m≤N h→∀i,(∫y:Plane,μ₀ h m i y)=1)
    (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0):
    let b:=fun h m i=>center (μ h m i t)
    let c:=fun h=>SourceRigidResidual.mean (b h k)
    let ell:=Scales.R L k/2
    let F:=fun h l=>canonicalVelocity (fun y=>(Scales.Gamma q L n*ConfigurationField.strength l)*μ h n l t y)
    (∀h i,Integrable (fun y:Plane=>μ h n i t y • y) volume ∧
      Integrable (fun y:Plane=>μ h n i t y*‖y-b h n i‖^2) volume ∧
      0≤variance (μ h n i t)) ∧
    (∀l h x,x∈Metric.closedBall (c h) (2*Scales.d q L k)→
      ContDiffAt ℝ 2 (F h l) x ∧ ‖fderiv ℝ (fderiv ℝ (F h l)) x‖≤2*Scales.Gamma q L n/ell^3) ∧
    ∀l z,z∈Metric.closedBall (0:Plane) (2*Scales.d q L k)→
      ‖fderiv ℝ (fderiv ℝ (F 0 l)) (c 0+z)-fderiv ℝ (fderiv ℝ (F 1 l)) (c 1+z)‖≤
        Scales.Gamma q L n*((6/ell^4)*‖(c 0-b 0 n l)-(c 1-b 1 n l)‖+
          (176/ell^5)*(variance (μ 0 n l t)+variance (μ 1 n l t))) :=by
  dsimp only
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h=>SourceRigidResidual.mean (b h k)
  let ell:=Scales.R L k/2
  let F:=fun h l=>canonicalVelocity (fun y=>(Scales.Gamma q L n*ConfigurationField.strength l)*μ h n l t y)
  have hδ:0<δ:=(div_pos (Scales.h_pos L) (by norm_num : (0:ℝ)<2)).trans_le hMargin
  have hkN (h:Fin 2):k≤N h:=hkn.le.trans (hnN h)
  have hell:0<ell:=half_pos (Scales.R_pos L k)
  have hGeometry:=HierarchySourceMeanBallGapC1.at_time hq hL hδ.le hδmax hMargin
    hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier
  have hGap (h:Fin 2) (l:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (c h) (2*Scales.d q L k)):
      ell≤‖x-b h n l‖:=by
    have hh:=(hGeometry.2.2 k n hkn.ne hkN hnN h x hx).1 l
    rw [max_eq_left (StoppedHierarchySeparation.radius_antitone
      (Scales.L_pos_of_log_eight_le hL).le hkn.le)] at hh
    exact hh
  have hActive (h:Fin 2) (l:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (c h) (2*Scales.d q L k)):
      ∀ᵐy∂(volume:Measure Plane),μ h n l t y≠0→ell≤‖x-y‖:=by
    have hh:=(hGeometry.2.2 k n hkn.ne hkN hnN h x hx).2 l
    simpa only [max_eq_left (StoppedHierarchySeparation.radius_antitone
      (Scales.L_pos_of_log_eight_le hL).le hkn.le)] using hh
  have hFlow (h:Fin 2):Flow.IsInvertibleRegularLagrangianFlowOn t
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h):=(hflow h).restrict (ht h).1 (ht h).2
  have hTransport (h:Fin 2) (l:Fin 4):Flow.ExactTransportOn t (μ h n l) (μ₀ h n l) (X h):=
    (htr h n (hnN h) l).restrict (ht h).2
  have hx (h:Fin 2):c h∈Metric.closedBall (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    apply Metric.closedBall_subset_closedBall _ (hGeometry.2.1 h k (hkN h))
    have hh:=mul_nonneg hδ.le (Scales.R_pos L k).le
    simpa only [two_mul,mul_add,add_mul] using le_add_of_nonneg_right hh
  have hBase:=HierarchyNthSourceJetComparison.at_time (q:=q) hL hδ hδmax hkn hFlow
    (fun h l=>μ h n l) (fun h l=>μ₀ h n l) hTransport
    (fun h l=>h1 h n (hnN h) l) (fun h l=>hTop h n (hnN h) l)
    (fun h l=>hpos h n (hnN h) l) (fun h l=>hmass h n (hnN h) l)
    t ⟨(ht 0).1,le_rfl⟩ Z c (fun h l=>hcarrier h n (hnN h) l) hx
  have hRnk:Scales.R L n≤Scales.R L k:=StoppedHierarchySeparation.radius_antitone
    (Scales.L_pos_of_log_eight_le hL).le hkn.le
  have hFar:4*(2*δ*Scales.R L n)≤ell:=by
    calc
      _≤8*(1/64)*Scales.R L n:=by nlinarith only [hδmax,Scales.R_pos L n]
      _≤Scales.R L k/2:=by linarith only [hRnk,Scales.R_pos L n]
      _=ell:=rfl
  have hAbs (l:Fin 4):|ConfigurationField.strength l|=1:=by
    fin_cases l <;> norm_num [ConfigurationField.strength]
  refine ⟨?_,?_,?_⟩
  · intro h i
    refine ⟨(hBase.1 h i).1,?_,(hBase.1 h i).2.2.2⟩
    fin_cases h
    · exact (hBase.2.1 i).2.2.1
    · exact (hBase.2.1 i).2.2.2.1
  · intro l h x hxBall
    have hp:=hGeometry.1 h n (hnN h) l
    have hI:=memLp_one_iff_integrable.mp hp.1
    have hs:=SeparatedCanonicalAllDerivatives.all_orders hI hp.2.2.1 hp.2.2.2.1
      hell (hActive h l x hxBall) 0
    have hh:=HierarchyExteriorHessian.canonical_hessian_bound hI hp.2.2.1 hp.2.2.2.1
      hell (hActive h l x hxBall)
    have he:F h l=(Scales.Gamma q L n*ConfigurationField.strength l) • canonicalVelocity (μ h n l t):=
      CanonicalHierarchyComponent.canonical_mul _ _
    refine ⟨?_,?_⟩
    · change ContDiffAt ℝ 2 (F h l) x
      rw [he]
      have hs2:ContDiffAt ℝ 2 (canonicalVelocity (μ h n l t)) x:=
        hs.2.2.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
      exact hs2.const_smul (Scales.Gamma q L n*ConfigurationField.strength l)
    · change ‖fderiv ℝ (fderiv ℝ (F h l)) x‖≤2*Scales.Gamma q L n/ell^3
      rw [he,fderiv_const_smul_field,fderiv_const_smul_field,Pi.smul_apply,norm_smul,
        Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L n),hAbs l,mul_one]
      exact (mul_le_mul_of_nonneg_left hh.2.2 (Scales.Gamma_pos q L n).le).trans_eq (by ring)
  · intro l z hz
    have hzH (h:Fin 2):c h+z∈Metric.closedBall (c h) (2*Scales.d q L k):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    have hp0:=hGeometry.1 0 n (hnN 0) l
    have hp1:=hGeometry.1 1 n (hnN 1) l
    have hCmp:=TwoCenterProbabilityKernelJetDifference.bounds hp0.2.1 hp1.2.1
      hp0.2.2.1 hp1.2.2.1 hp0.2.2.2.1 hp1.2.2.2.1
      (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hδ) (Scales.R_pos L n)) hell hFar
      (hBase.1 0 l).2.2.1 (hBase.1 1 l).2.2.1
      (Scales.Gamma q L n*ConfigurationField.strength l) (c 0+z) (c 1+z)
      (hGap 0 l _ (hzH 0)) (hGap 1 l _ (hzH 1))
    rcases hCmp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh⟩
    change ‖fderiv ℝ (fderiv ℝ (F 0 l)) (c 0+z)-
      fderiv ℝ (fderiv ℝ (F 1 l)) (c 1+z)‖≤
      |Scales.Gamma q L n*ConfigurationField.strength l| *
        ((6/ell^4)*‖(c 0+z-b 0 n l)-(c 1+z-b 1 n l)‖+
          (176/ell^5)*(variance (μ 0 n l t)+variance (μ 1 n l t))) at hh
    have hCancel:(c 0+z-b 0 n l)-(c 1+z-b 1 n l)=(c 0-b 0 n l)-(c 1-b 1 n l):=by
      rw [add_sub_right_comm (c 0) z (b 0 n l),add_sub_right_comm (c 1) z (b 1 n l),
        add_sub_add_right_eq_sub]
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L n),hAbs l,mul_one,hCancel] at hh
    exact hh

end EulerLean.Patch.HierarchyNthSourceMeanBallDerivativesC1
