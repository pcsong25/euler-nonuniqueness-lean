import EulerLean.Patch.SourceChartPhysicalRadiusC1
import EulerLean.Patch.PairVariance
import EulerLean.Vortex.SourceRigidResidual
import EulerLean.Vortex.GeneralPairs

/-!
# Grouped cost of actual source-box probability densities

Printed43--44,48. Genuine current unit probabilities, actual centered
d-cores and the actual normalized-density source chart give the cost.
Both first integrals precede normalized centers; square integrability
precedes variance bounds. Both neutral products and all four variances
remain literal. No impulse, rate, moment cap or transported law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceBoxNeutralCost
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

theorem bound {d:ℝ} (hd:0<d) (μ:Fin 4→Plane→ℝ)
    (h1:∀i,MemLp (μ i) 1 volume) (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ i x)
    (hmass:∀i,(∫x:Plane,μ i x)=1)
    (hCore:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ i)) d→μ i x=0)
    (hChart:∃a:FullChartSmooth.Parameters,a.1∈smallSaddleBox ∧ ‖a.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density d 1 (μ i)))=
        FullChartSmooth.inverseTuple a):
    let b:=fun i=>center (μ i)
    let c:=SourceRigidResidual.mean b
    let product1:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)
    let product2:=‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)
    let cost:=product1+product2+∑i:Fin 4,variance (μ i)
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume ∧
      Integrable (fun y:Plane=>CanonicalSpatialRescaling.density d 1 (μ i) y • y) volume ∧
      center (CanonicalSpatialRescaling.density d 1 (μ i))=d⁻¹ • b i ∧
      Integrable (fun x:Plane=>μ i x*‖x-b i‖^2) volume ∧
      0≤variance (μ i) ∧ variance (μ i)≤d^2) ∧
    (∀i,‖b i-c‖≤2*d) ∧ (∀i j:Fin 4,‖b i-b j‖≤4*d) ∧
    (‖GeneralPairs.d₁ b‖≤4*d ∧ ‖GeneralPairs.m₁ b-c‖≤2*d ∧
      ‖GeneralPairs.d₂ b‖≤4*d ∧ ‖GeneralPairs.m₂ b-c‖≤2*d) ∧
    (∑i:Fin 4,variance (μ i))≤4*d^2 ∧
    (product1≤24*d^2 ∧ product2≤24*d^2) ∧ 0≤cost ∧ cost≤52*d^2:=by
  dsimp only
  classical
  let b:=fun i=>center (μ i)
  let c:=SourceRigidResidual.mean b
  change (∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b i) d→μ i x=0) at hCore
  obtain ⟨a,ha,hξ,hAxes⟩:=hChart
  have hA:|a.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith [ha.1.1],by linarith [ha.1.2]⟩
  have hU:|a.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith [ha.2.1.1],by linarith [ha.2.1.2]⟩
  have hV:|a.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith [ha.2.2.1],by linarith [ha.2.2.2]⟩
  have hRadius:=SourceChartPhysicalRadiusC1.bound_at hd μ hTop b (fun _=>d) hCore hA hU hV hξ hAxes
  have hMean (i:Fin 4):‖b i-c‖≤2*d:=hRadius.2 i
  have hDiam (i j:Fin 4):‖b i-b j‖≤4*d:=by
    exact (norm_sub_le_norm_sub_add_norm_sub (b i) c (b j)).trans
      ((add_le_add (hMean i) (by simpa only [norm_sub_rev] using hMean j)).trans_eq (by ring))
  have hQ:GeneralPairs.q b=((b 0-b 1)+(b 2-b 3))/2:=by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂];ring
  have hQBound:‖GeneralPairs.q b‖≤4*d:=by
    rw [hQ,norm_div];norm_num only [Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hDiam 0 1) (hDiam 2 3)))
      (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hMid1:GeneralPairs.m₁ b-c=GeneralPairs.q b/2:=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMid2:GeneralPairs.m₂ b-c=-(GeneralPairs.q b/2):=by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMidBound1:‖GeneralPairs.m₁ b-c‖≤2*d:=by
    rw [hMid1,norm_div];norm_num only [Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right hQBound (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hMidBound2:‖GeneralPairs.m₂ b-c‖≤2*d:=by
    rw [hMid2,norm_neg,norm_div];norm_num only [Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right hQBound (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hSquareI (i:Fin 4):Integrable (fun x:Plane=>μ i x*‖x-b i‖^2) volume:=
    (PairVariance.integrable_centered_moments (hTop i) (hCore i) (b i)).2.2
  have hVar (i:Fin 4):0≤variance (μ i) ∧ variance (μ i)≤d^2:=by
    have hBound:∀ᵐx∂(volume:Measure Plane),μ i x*‖x-b i‖^2≤μ i x*d^2:=by
      filter_upwards [hpos i,hCore i] with x hx hcx
      by_cases hin:x∈Metric.closedBall (b i) d
      · have hh:‖x-b i‖≤d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hx
      · simp only [hcx hin,zero_mul,le_refl]
    refine ⟨integral_nonneg_of_ae ((hpos i).mono fun x hx=>mul_nonneg hx (sq_nonneg _)),?_⟩
    have hh:=integral_mono_ae (hSquareI i) ((memLp_one_iff_integrable.mp (h1 i)).mul_const _) hBound
    simpa only [variance,b,integral_mul_const,hmass i,one_mul] using hh
  have hSumVar:(∑i:Fin 4,variance (μ i))≤4*d^2:=by
    calc
      _≤∑i:Fin 4,d^2:=Finset.sum_le_sum fun i _=>(hVar i).2
      _=4*d^2:=by simp
  have hProduct (i j:Fin 4) (hMid:‖(b i+b j)/2-c‖≤2*d):
      ‖b i-b j‖*(‖(b i+b j)/2-c‖+‖b i-b j‖)≤24*d^2:=
    (mul_le_mul (hDiam i j) (add_le_add hMid (hDiam i j))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hCostNonneg:0≤‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+∑i:Fin 4,variance (μ i):=
    add_nonneg (add_nonneg (by positivity) (by positivity)) (Finset.sum_nonneg fun i _=>(hVar i).1)
  refine ⟨fun i=>⟨(hRadius.1 i).1,(hRadius.1 i).2.1,(hRadius.1 i).2.2,
    hSquareI i,(hVar i).1,(hVar i).2⟩,hMean,hDiam,
    ⟨hDiam 0 2,hMidBound1,hDiam 1 3,hMidBound2⟩,hSumVar,
    ⟨hProduct 0 2 hMidBound1,hProduct 1 3 hMidBound2⟩,hCostNonneg,?_⟩
  exact (add_le_add (add_le_add (hProduct 0 2 hMidBound1) (hProduct 1 3 hMidBound2)) hSumVar).trans_eq (by ring)

end EulerLean.Patch.SourceBoxNeutralCost
