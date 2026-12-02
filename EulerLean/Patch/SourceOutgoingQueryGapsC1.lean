import EulerLean.Vortex.SourceOutgoingPairGeometry
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.TransportMoment
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# All actual outgoing point and active-core gaps at one original query

Source PDF30--32,41--42. Existing genuine outgoing self_separation gives
ALL six normalized centroid gaps from the two actual pair annuli and
midpoint separation. Positive physical dilation and honest small cores
then give point-to-other-core and ordered core-to-core clearance ap*d/2.
The source radius is included in every triangle; no desired gap is input.

The source query derives current Top and weighted first integrability
from the SAME original canonical RLF/tag transport and honest current
centroid-centered AE cores. The normalized configuration is DEFINED from
those actual raw centroids, with an arbitrary frozen translation. All
three other tags remain present, independently of a later modeled P.
No whole-region D/4 estimate, sign/velocity law, temporal jet, phase,
concentration or continuation claim is duplicated or inferred.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceOutgoingQueryGapsC1
open Set Filter MeasureTheory Euler
open Vortex.ConfigurationField Vortex.GeneralPairs
open scoped ENNReal Topology

theorem scaled_gaps (B:Configuration) {d D ap r:ℝ} (hd:0<d)
    (hD:4≤D) (hQ:D≤‖q B‖) (hap:0<ap) (hapmax:ap≤1/2)
    (hlo₁:ap≤‖d₁ B‖) (hhi₁:‖d₁ B‖≤2) (hlo₂:ap≤‖d₂ B‖) (hhi₂:‖d₂ B‖≤2)
    (hr:0≤r) (hrmax:r≤ap/8) (c:Plane) :
    (∀i j:Fin 4,i≠j→ap*d≤‖(c+d • B i)-(c+d • B j)‖) ∧
    (∀i j:Fin 4,i≠j→∀y∈Metric.closedBall (c+d • B j) (d*r),
      ap*d/2≤‖(c+d • B i)-y‖) ∧
    ∀i j:Fin 4,i≠j→∀y∈Metric.closedBall (c+d • B i) (d*r),
      ∀z∈Metric.closedBall (c+d • B j) (d*r),ap*d/2≤‖y-z‖:=by
  have hSepN:=(Vortex.SourceOutgoingPairGeometry.self_separation B hD hQ hhi₁ hhi₂ hap hapmax hlo₁ hlo₂).1
  have hSep (i j:Fin 4) (hij:i≠j):ap*d≤dist (c+d • B i) (c+d • B j):=by
    have hEq:(c+d • B i)-(c+d • B j)=d • (B i-B j):=by rw [smul_sub,add_sub_add_left_eq_sub]
    rw [dist_eq_norm,hEq,norm_smul,Real.norm_of_nonneg hd.le]
    simpa only [mul_comm ap d] using mul_le_mul_of_nonneg_left (hSepN i j hij) hd.le
  have hSmall:2*(d*r)≤ap*d/2:=by
    have hh:2*r≤ap/2:=by
      calc
        _≤2*(ap/8):=mul_le_mul_of_nonneg_left hrmax (by norm_num)
        _=ap*(1/4):=by ring
        _≤ap*(1/2):=mul_le_mul_of_nonneg_left (by norm_num) hap.le
        _=ap/2:=by ring
    calc
      _=d*(2*r):=by ring
      _≤d*(ap/2):=mul_le_mul_of_nonneg_left hh hd.le
      _=ap*d/2:=by ring
  have hRadius:d*r≤ap*d/2:=by
    calc
      _=1*(d*r):=(one_mul _).symm
      _≤2*(d*r):=mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hd.le hr)
      _≤ap*d/2:=hSmall
  have hRemain:ap*d/2+2*(d*r)≤ap*d:=by
    calc
      _≤ap*d/2+ap*d/2:=add_le_add le_rfl hSmall
      _=ap*d:=by ring
  refine ⟨by intro i j hij;simpa only [dist_eq_norm] using hSep i j hij,?_,?_⟩
  · intro i j hij y hy
    have hTri:ap*d≤dist (c+d • B i) y+d*r:=
      (hSep i j hij).trans ((dist_triangle _ y _).trans (add_le_add le_rfl (Metric.mem_closedBall.mp hy)))
    have hh:ap*d/2+d*r≤ap*d:=by
      calc
        _≤ap*d/2+ap*d/2:=add_le_add le_rfl hRadius
        _=ap*d:=by ring
    have hGap:ap*d/2≤dist (c+d • B i) y:=(add_le_add_iff_right (d*r)).mp (hh.trans hTri)
    simpa only [dist_eq_norm] using hGap
  · intro i j hij y hy z hz
    have hy':dist (c+d • B i) y≤d*r:=by simpa only [dist_comm] using Metric.mem_closedBall.mp hy
    have hTri:ap*d≤dist y z+2*(d*r):=by
      calc
        _≤dist (c+d • B i) (c+d • B j):=hSep i j hij
        _≤dist (c+d • B i) y+dist y z+dist z (c+d • B j):=dist_triangle4 _ y z _
        _≤d*r+dist y z+d*r:=add_le_add (add_le_add hy' le_rfl) (Metric.mem_closedBall.mp hz)
        _=dist y z+2*(d*r):=by ring
    have hh:ap*d/2≤dist y z:=(add_le_add_iff_right (2*(d*r))).mp (hRemain.trans hTri)
    simpa only [dist_eq_norm] using hh

theorem at_time {T d D ap r:ℝ} (hd:0<d) (hD:4≤D) (hap:0<ap) (hapmax:ap≤1/2)
    (hr:0≤r) (hrmax:r≤ap/8)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (hTop:∀i,MemLp (μ₀ i) ⊤ volume) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (c:Plane)
    (hcarrier:∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportMoment.centroid (μ i) t) (d*r)→μ i t y=0)
    (hGeometry:let B:=fun i:Fin 4=>d⁻¹ • (TransportMoment.centroid (μ i) t-c)
      D≤‖q B‖ ∧ ap≤‖d₁ B‖ ∧ ‖d₁ B‖≤2 ∧ ap≤‖d₂ B‖ ∧ ‖d₂ B‖≤2) :
    (∀i,Integrable (fun y:Plane=>μ i t y • y) volume) ∧
    (∀i j:Fin 4,i≠j→ap*d≤‖TransportMoment.centroid (μ i) t-TransportMoment.centroid (μ j) t‖) ∧
    (∀i:Fin 4,∀j∈Finset.univ.erase i,∀ᵐy∂(volume:Measure Plane),
      μ j t y≠0→ap*d/2≤‖TransportMoment.centroid (μ i) t-y‖) ∧
    ∀i:Fin 4,∀ᵐy∂(volume:Measure Plane),μ i t y≠0→∀j∈Finset.univ.erase i,
      ∀ᵐz∂(volume:Measure Plane),μ j t z≠0→ap*d/2≤‖y-z‖:=by
  let B:=fun i:Fin 4=>d⁻¹ • (TransportMoment.centroid (μ i) t-c)
  have hFirst (i:Fin 4):Integrable (fun y:Plane=>μ i t y • y) volume:=
    CenteredDensityEstimate.integrable_weighted
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t ht).1
      (hcarrier i) continuousOn_id
  have hCenters (i:Fin 4):c+d • B i=TransportMoment.centroid (μ i) t:=by
    dsimp only [B]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]
  have hG:=scaled_gaps B hd hD hGeometry.1 hap hapmax hGeometry.2.1 hGeometry.2.2.1
    hGeometry.2.2.2.1 hGeometry.2.2.2.2 hr hrmax c
  simp only [hCenters] at hG
  have hCore (i:Fin 4):∀ᵐy∂(volume:Measure Plane),μ i t y≠0→
      y∈Metric.closedBall (TransportMoment.centroid (μ i) t) (d*r):=by
    filter_upwards [hcarrier i] with y hy hn
    by_contra hout
    exact hn (hy hout)
  refine ⟨hFirst,hG.1,?_,?_⟩
  · intro i j hj
    filter_upwards [hCore j] with y hy hn
    exact hG.2.1 i j (Finset.mem_erase.mp hj).1.symm y (hy hn)
  · intro i
    filter_upwards [hCore i] with y hy hn j hj
    filter_upwards [hCore j] with z hz hnz
    exact hG.2.2 i j (Finset.mem_erase.mp hj).1.symm y (hy hn) z (hz hnz)

end EulerLean.Patch.SourceOutgoingQueryGapsC1
