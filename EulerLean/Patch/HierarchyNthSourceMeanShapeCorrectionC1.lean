import EulerLean.Patch.HierarchyNthSourceMeanBallDerivativesC1
import EulerLean.Patch.UnsignedConfigurationTaylorDifference
import EulerLean.Patch.SourceChartPhysicalRadiusC1

/-!
# Actual fine-source observing-centroid shape restoration

Source printed51. ONLY the receiving configuration k has an actual
normalized-density chart. Original transport derives its moments and
radius2d before the genuine whole-ball fine-source Hessians are used.
Unsigned affine cancellation and the QUIET squared-position weight
survive the exact FOUR signed-component sum, on original tau_n/R_k.
No source-n chart/graph, patch-average or desired Hessian/radius is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceMeanShapeCorrectionC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex FullChartSmooth
open CanonicalSpatialRescaling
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
      y∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t y=0) :
    let d:=Scales.d q L k
    let b:=fun h m i=>center (μ h m i t)
    let c:=fun h=>SourceRigidResidual.mean (b h k)
    let Y:=fun h i=>d⁻¹ • (b h k i-c h)
    let ell:=Scales.R L k/2
    let F:=fun h l=>canonicalVelocity (fun y=>(Scales.Gamma q L n*ConfigurationField.strength l)*μ h n l t y)
    let u:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun m i=>μ h m i t) n
    let e:=fun h l=>SourceRigidResidual.mean (fun i=>F h l (b h k i))-F h l (c h)
    let E:=fun h=>SourceRigidResidual.mean (fun i=>u h (b h k i))-u h (c h)
    let Hs:=2*Scales.Gamma q L n/ell^3
    let Hdelta:=fun l=>Scales.Gamma q L n*((6/ell^4)*‖(c 0-b 0 n l)-(c 1-b 1 n l)‖+
      (176/ell^5)*(variance (μ 0 n l t)+variance (μ 1 n l t)))
    let Jquiet:=∑i:Fin 4,‖Y 0 i‖^2
    let Bshape:=Hs*d^2*2*‖Y 1-Y 0‖
    let B:=4*Bshape+(∑l:Fin 4,Hdelta l)*d^2*Jquiet/4
    ∀p:Fin 2→Parameters,(∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h k i t)))=inverseTuple (p h))→
    (∀h i,Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h k i t) y • y) volume ∧
      center (density d 1 (μ h k i t))=d⁻¹ • b h k i) ∧
    (∀h i,‖Y h i‖≤2) ∧
    (∀l:Fin 4,(∀h,e h l=SourceRigidResidual.mean (fun i=>F h l (b h k i)-F h l (c h)-
      fderiv ℝ (F h l) (c h) (b h k i-c h))) ∧
      ‖e 1 l-e 0 l‖≤Bshape+Hdelta l*d^2*Jquiet/4) ∧
    (∀h,E h=∑l:Fin 4,e h l) ∧ ‖E 1-E 0‖≤B ∧
    ‖(Scales.tau q L n/Scales.R L k) • (E 1-E 0)‖≤(Scales.tau q L n/Scales.R L k)*B:=by
  dsimp only
  classical
  let d:=Scales.d q L k
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h=>SourceRigidResidual.mean (b h k)
  let Y:=fun h i=>d⁻¹ • (b h k i-c h)
  let ell:=Scales.R L k/2
  let F:=fun h l=>canonicalVelocity (fun y=>(Scales.Gamma q L n*ConfigurationField.strength l)*μ h n l t y)
  let u:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun m i=>μ h m i t) n
  let e:=fun h l=>SourceRigidResidual.mean (fun i=>F h l (b h k i))-F h l (c h)
  let E:=fun h=>SourceRigidResidual.mean (fun i=>u h (b h k i))-u h (c h)
  let Hs:=2*Scales.Gamma q L n/ell^3
  let Hdelta:=fun l=>Scales.Gamma q L n*((6/ell^4)*‖(c 0-b 0 n l)-(c 1-b 1 n l)‖+
    (176/ell^5)*(variance (μ 0 n l t)+variance (μ 1 n l t)))
  let Jquiet:=∑i:Fin 4,‖Y 0 i‖^2
  let Bshape:=Hs*d^2*2*‖Y 1-Y 0‖
  let B:=4*Bshape+(∑l:Fin 4,Hdelta l)*d^2*Jquiet/4
  intro p hp hξ hChart
  have hkN (h:Fin 2):k≤N h:=hkn.le.trans (hnN h)
  have hCurrent (h:Fin 2) (i:Fin 4):MemLp (μ h k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h k (hkN h) i) (hTop h k (hkN h) i) t (ht h)).1
  have hA (h:Fin 2):|(p h).1.1-1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).1.1,(hp h).1.2]
  have hU (h:Fin 2):|(p h).1.2.1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).2.1.1,(hp h).2.1.2]
  have hV (h:Fin 2):|(p h).1.2.2|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).2.2.1,(hp h).2.2.2]
  have hRadius (h:Fin 2):=
    SourceChartPhysicalRadiusC1.bound_at (Scales.d_pos q L k) (μ h k · t) (hCurrent h)
      (fun _=>Z h+(Scales.R L k:Plane)) (fun _=>δ*Scales.R L k)
      (fun i=>hcarrier h k (hkN h) i) (hA h) (hU h) (hV h) (hξ h) (hChart h)
  have hY (h:Fin 2) (i:Fin 4):‖Y h i‖≤2:=by
    have hh:‖b h k i-c h‖≤2*d:=(hRadius h).2 i
    change ‖d⁻¹ • (b h k i-c h)‖≤2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L k).le)]
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Scales.d_pos q L k).le)).trans_eq (by
      dsimp only [d]
      field_simp [(Scales.d_pos q L k).ne'])
  have hData:=HierarchyNthSourceMeanBallDerivativesC1.at_time hq hL hδmax hMargin hkn hnN
    hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier
  have hLabel (l:Fin 4):(∀h,e h l=SourceRigidResidual.mean (fun i=>F h l (b h k i)-F h l (c h)-
      fderiv ℝ (F h l) (c h) (b h k i-c h))) ∧
      ‖e 1 l-e 0 l‖≤Bshape+Hdelta l*d^2*Jquiet/4:=by
    have hDiff:∀z∈Metric.closedBall (0:Plane) (2*d),
        ‖fderiv ℝ (fderiv ℝ (F 1 l)) (c 1+z)-fderiv ℝ (fderiv ℝ (F 0 l)) (c 0+z)‖≤Hdelta l:=by
      intro z hz
      rw [norm_sub_rev]
      exact hData.2.2 l z hz
    have hD0:0≤Hdelta l:=(norm_nonneg _).trans (hDiff 0 (Metric.mem_closedBall.mpr (by
      simpa only [dist_self] using (mul_pos (by norm_num : (0:ℝ)<2) (Scales.d_pos q L k)).le)))
    have hell:0<ell:=half_pos (Scales.R_pos L k)
    have hh:=UnsignedConfigurationTaylorDifference.difference (Scales.d_pos q L k)
      (show (0:ℝ)≤2 by norm_num) (show 0≤Hs from div_nonneg
        (mul_nonneg (by norm_num : (0:ℝ)≤2) (Scales.Gamma_pos q L n).le) (pow_nonneg hell.le 3)) hD0
      (fun h=>b h k) (fun h=>F h l) hY
      (fun h x hx=>(hData.2.1 l h x (by simpa only [mul_comm (Scales.d q L k) 2] using hx)).1)
      (fun x hx=>(hData.2.1 l 1 x (by simpa only [mul_comm (Scales.d q L k) 2] using hx)).2)
      (fun z hz=>hDiff z (by simpa only [mul_comm (Scales.d q L k) 2] using hz))
    exact hh
  have hu (h:Fin 2) (x:Plane):u h x=∑l:Fin 4,F h l x:=by
    simp only [u,F,HierarchyVelocitySplitting.configuration,CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
  have hMean (h:Fin 2):SourceRigidResidual.mean (fun i=>u h (b h k i))=
      ∑l:Fin 4,SourceRigidResidual.mean (fun i=>F h l (b h k i)):=by
    simp_rw [hu]
    simp only [SourceRigidResidual.mean,Vortex.centroid]
    rw [←Finset.sum_div]
    simp only [Finset.sum_add_distrib]
  have hSum (h:Fin 2):E h=∑l:Fin 4,e h l:=by
    dsimp only [E,e]
    rw [hMean,hu,Finset.sum_sub_distrib]
  have hBound:‖E 1-E 0‖≤B:=by
    rw [hSum 1,hSum 0,←Finset.sum_sub_distrib]
    calc
      _≤∑l:Fin 4,‖e 1 l-e 0 l‖:=norm_sum_le _ _
      _≤∑l:Fin 4,(Bshape+Hdelta l*d^2*Jquiet/4):=
        Finset.sum_le_sum (fun l _=>(hLabel l).2)
      _=B:=by
        dsimp only [B]
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat,←Finset.sum_div,←Finset.sum_mul]
  refine ⟨fun h i=>(hRadius h).1 i,hY,hLabel,hSum,hBound,?_⟩
  have hClock:0≤Scales.tau q L n/Scales.R L k:=
    (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
  rw [norm_smul,Real.norm_of_nonneg hClock]
  exact mul_le_mul_of_nonneg_left hBound hClock

end EulerLean.Patch.HierarchyNthSourceMeanShapeCorrectionC1
