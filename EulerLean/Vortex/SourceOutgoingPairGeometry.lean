import EulerLean.Vortex.GeneralPairs
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Whole convex receiver regions from the source outgoing pair stops

Source PDF41--42, the stopped pair annuli and midpoint separation in
Lemma5.3. The two literal midpoint-centered closed balls contain BOTH
component double-balls in each neutral pair. Every point of each region
has H/4 clearance from BOTH companion centroids, using only |q|>=H>=4,
pair lengths<=2 and0<=r<=1/4. No cone, chart or point ODE is assumed.

The positive physical-dilation corollary transfers entire regions by the
actual scalar image of closed balls, not merely their endpoints. Genuine
positive lower bounds for both pair lengths separately yield all six
actual centroid gaps and collision freedom. No carrier, density, moment,
trajectory, exterior cap, reference matching, growth or nonexit is claimed.
Actual density applications must first derive their centroid normalization
and keep the remote connecting-region hypotheses separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingPairGeometry
open Set ConfigurationField GeneralPairs

private theorem half_distance (a b:Plane) :
    ‖a-(a+b)/2‖=‖a-b‖/2 := by
  have he:a-(a+b)/2=(a-b)/2:=by
    rw [add_div,sub_add_eq_sub_sub,sub_half,←sub_div]
  rw [he,norm_div]
  norm_num only [Complex.norm_ofNat]

theorem regions (y:Configuration) {H r:ℝ} (hH:4≤H) (hQ:H≤‖q y‖)
    (hD₁:‖d₁ y‖≤2) (hD₂:‖d₂ y‖≤2) (_hr:0≤r) (hrmax:r≤1/4) :
    let S₁:=Metric.closedBall (m₁ y) (‖d₁ y‖/2+2*r)
    let S₂:=Metric.closedBall (m₂ y) (‖d₂ y‖/2+2*r)
    Convex ℝ S₁ ∧ Convex ℝ S₂ ∧
      (∀i:Fin 4,i=0∨i=2→Metric.closedBall (y i) (2*r)⊆S₁) ∧
      (∀i:Fin 4,i=1∨i=3→Metric.closedBall (y i) (2*r)⊆S₂) ∧
      (∀x∈S₁,H/4≤‖x-y 1‖ ∧ H/4≤‖x-y 3‖) ∧
      (∀x∈S₂,H/4≤‖x-y 0‖ ∧ H/4≤‖x-y 2‖) ∧ 4*r≤H/4 :=by
  dsimp only
  have hFirst (i:Fin 4) (hi:i=0∨i=2):dist (y i) (m₁ y)=‖d₁ y‖/2:=by
    rcases hi with rfl|rfl
    · simpa only [m₁,d₁,dist_eq_norm] using half_distance (y 0) (y 2)
    · simpa only [m₁,d₁,add_comm,norm_sub_rev,dist_eq_norm] using half_distance (y 2) (y 0)
  have hSecond (i:Fin 4) (hi:i=1∨i=3):dist (y i) (m₂ y)=‖d₂ y‖/2:=by
    rcases hi with rfl|rfl
    · simpa only [m₂,d₂,dist_eq_norm] using half_distance (y 1) (y 3)
    · simpa only [m₂,d₂,add_comm,norm_sub_rev,dist_eq_norm] using half_distance (y 3) (y 1)
  have hObs₁ (i:Fin 4) (hi:i=0∨i=2):
      Metric.closedBall (y i) (2*r)⊆Metric.closedBall (m₁ y) (‖d₁ y‖/2+2*r):=by
    apply Metric.closedBall_subset_closedBall'
    rw [hFirst i hi]
    exact le_of_eq (add_comm _ _)
  have hObs₂ (i:Fin 4) (hi:i=1∨i=3):
      Metric.closedBall (y i) (2*r)⊆Metric.closedBall (m₂ y) (‖d₂ y‖/2+2*r):=by
    apply Metric.closedBall_subset_closedBall'
    rw [hSecond i hi]
    exact le_of_eq (add_comm _ _)
  have hGap {m n:Plane} {R:ℝ} (hMid:H≤dist m n) (hR:R≤1+2*r)
      {x z:Plane} (hx:x∈Metric.closedBall m R) (hz:dist z n≤1):H/4≤dist x z:=by
    have hx':dist m x≤R:=by simpa only [dist_comm] using Metric.mem_closedBall.mp hx
    have hTriangle:dist m n≤dist m x+dist x z+dist z n:=
      (dist_triangle m x n).trans (by linarith only [dist_triangle x z n])
    linarith only [hMid,hR,hx',hz,hTriangle,hH,hrmax]
  have hMid:H≤dist (m₁ y) (m₂ y):=by simpa only [q,dist_eq_norm] using hQ
  have hMid':H≤dist (m₂ y) (m₁ y):=by simpa only [dist_comm] using hMid
  refine ⟨convex_closedBall _ _,convex_closedBall _ _,hObs₁,hObs₂,?_,?_,?_⟩
  · intro x hx
    have hz₁:dist (y 1) (m₂ y)≤1:=by rw [hSecond 1 (Or.inl rfl)];linarith only [hD₂]
    have hz₃:dist (y 3) (m₂ y)≤1:=by rw [hSecond 3 (Or.inr rfl)];linarith only [hD₂]
    simpa only [dist_eq_norm] using
      And.intro (hGap hMid (by linarith only [hD₁]) hx hz₁)
        (hGap hMid (by linarith only [hD₁]) hx hz₃)
  · intro x hx
    have hz₀:dist (y 0) (m₁ y)≤1:=by rw [hFirst 0 (Or.inl rfl)];linarith only [hD₁]
    have hz₂:dist (y 2) (m₁ y)≤1:=by rw [hFirst 2 (Or.inr rfl)];linarith only [hD₁]
    simpa only [dist_eq_norm] using
      And.intro (hGap hMid' (by linarith only [hD₂]) hx hz₀)
        (hGap hMid' (by linarith only [hD₂]) hx hz₂)
  · linarith only [hH,hrmax]

/-- Positive physical dilation preserves the entire convex receiver regions. -/
theorem scaled_regions (y:Configuration) {d H r:ℝ} (hd:0<d)
    (hH:4≤H) (hQ:H≤‖q y‖) (hD₁:‖d₁ y‖≤2) (hD₂:‖d₂ y‖≤2)
    (hr:0≤r) (hrmax:r≤1/4) :
    let S₁:=Metric.closedBall (d • m₁ y) (d*(‖d₁ y‖/2+2*r))
    let S₂:=Metric.closedBall (d • m₂ y) (d*(‖d₂ y‖/2+2*r))
    Convex ℝ S₁ ∧ Convex ℝ S₂ ∧
      (∀i:Fin 4,i=0∨i=2→Metric.closedBall (d • y i) (2*(d*r))⊆S₁) ∧
      (∀i:Fin 4,i=1∨i=3→Metric.closedBall (d • y i) (2*(d*r))⊆S₂) ∧
      (∀x∈S₁,d*(H/4)≤‖x-d • y 1‖ ∧ d*(H/4)≤‖x-d • y 3‖) ∧
      (∀x∈S₂,d*(H/4)≤‖x-d • y 0‖ ∧ d*(H/4)≤‖x-d • y 2‖) ∧
      4*(d*r)≤d*(H/4) :=by
  dsimp only
  have hR:=regions y hH hQ hD₁ hD₂ hr hrmax
  have hImage (b:Plane) (R:ℝ):
      (fun z:Plane=>d • z) '' Metric.closedBall b R=Metric.closedBall (d • b) (d*R):=by
    simpa only [Real.norm_of_nonneg hd.le] using Metric.smul_image_closedBall hd.ne' b R
  have hRadius:d*(2*r)=2*(d*r):=by rw [mul_left_comm]
  have hObs₁ (i:Fin 4) (hi:i=0∨i=2):
      Metric.closedBall (d • y i) (2*(d*r))⊆Metric.closedBall (d • m₁ y) (d*(‖d₁ y‖/2+2*r)):=by
    rw [←hRadius,←hImage,←hImage]
    exact image_mono (hR.2.2.1 i hi)
  have hObs₂ (i:Fin 4) (hi:i=1∨i=3):
      Metric.closedBall (d • y i) (2*(d*r))⊆Metric.closedBall (d • m₂ y) (d*(‖d₂ y‖/2+2*r)):=by
    rw [←hRadius,←hImage,←hImage]
    exact image_mono (hR.2.2.2.1 i hi)
  have hGap (b:Plane) (R:ℝ) (j:Fin 4)
      (hG:∀z∈Metric.closedBall b R,H/4≤‖z-y j‖)
      {x:Plane} (hx:x∈Metric.closedBall (d • b) (d*R)):
      d*(H/4)≤‖x-d • y j‖:=by
    rw [←hImage] at hx
    obtain ⟨z,hz,rfl⟩:=hx
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hG z hz) hd.le
  refine ⟨convex_closedBall _ _,convex_closedBall _ _,hObs₁,hObs₂,?_,?_,?_⟩
  · intro x hx
    exact ⟨hGap _ _ 1 (fun z hz=>(hR.2.2.2.2.1 z hz).1) hx,
      hGap _ _ 3 (fun z hz=>(hR.2.2.2.2.1 z hz).2) hx⟩
  · intro x hx
    exact ⟨hGap _ _ 0 (fun z hz=>(hR.2.2.2.2.2.1 z hz).1) hx,
      hGap _ _ 2 (fun z hz=>(hR.2.2.2.2.2.1 z hz).2) hx⟩
  · simpa only [mul_left_comm d 4 r] using mul_le_mul_of_nonneg_left hR.2.2.2.2.2.2 hd.le

theorem self_separation (y:Configuration) {H a:ℝ} (hH:4≤H) (hQ:H≤‖q y‖)
    (hD₁:‖d₁ y‖≤2) (hD₂:‖d₂ y‖≤2) (ha:0<a) (hamax:a≤1/2)
    (hlo₁:a≤‖d₁ y‖) (hlo₂:a≤‖d₂ y‖) :
    (∀i j:Fin 4,i≠j→a≤‖y i-y j‖) ∧ y∈ConfigurationField.collisionFree :=by
  have hR:=regions y hH hQ hD₁ hD₂ (r:=0) le_rfl (by norm_num)
  have hMem₁ (i:Fin 4) (hi:i=0∨i=2):
      y i∈Metric.closedBall (m₁ y) (‖d₁ y‖/2+2*(0:ℝ)):=
    hR.2.2.1 i hi (by simp)
  have h01:a≤‖y 0-y 1‖:=by linarith only [(hR.2.2.2.2.1 _ (hMem₁ 0 (Or.inl rfl))).1,hH,hamax]
  have h03:a≤‖y 0-y 3‖:=by linarith only [(hR.2.2.2.2.1 _ (hMem₁ 0 (Or.inl rfl))).2,hH,hamax]
  have h21:a≤‖y 2-y 1‖:=by linarith only [(hR.2.2.2.2.1 _ (hMem₁ 2 (Or.inr rfl))).1,hH,hamax]
  have h23:a≤‖y 2-y 3‖:=by linarith only [(hR.2.2.2.2.1 _ (hMem₁ 2 (Or.inr rfl))).2,hH,hamax]
  have h02:a≤‖y 0-y 2‖:=hlo₁
  have h13:a≤‖y 1-y 3‖:=hlo₂
  have h10:a≤‖y 1-y 0‖:=by simpa only [norm_sub_rev] using h01
  have h30:a≤‖y 3-y 0‖:=by simpa only [norm_sub_rev] using h03
  have h12:a≤‖y 1-y 2‖:=by simpa only [norm_sub_rev] using h21
  have h32:a≤‖y 3-y 2‖:=by simpa only [norm_sub_rev] using h23
  have h20:a≤‖y 2-y 0‖:=by simpa only [norm_sub_rev] using h02
  have h31:a≤‖y 3-y 1‖:=by simpa only [norm_sub_rev] using h13
  have hAll:∀i j:Fin 4,i≠j→a≤‖y i-y j‖:=by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | assumption
  refine ⟨hAll,?_⟩
  intro i j hij
  exact sub_ne_zero.mp (norm_pos_iff.mp (ha.trans_le (hAll i j hij)))

end EulerLean.Vortex.SourceOutgoingPairGeometry
