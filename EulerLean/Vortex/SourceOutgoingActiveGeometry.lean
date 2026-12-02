import EulerLean.Vortex.SourceOutgoingPairGeometry

/-!
# Genuine active-source clearance for outgoing companion pairs

Source PDF41--42. The source core radius is included in the direct
midpoint triangle: D-2-3r>=D/4 for D>=4,r<=1/4. This gives genuine
receiver-to-ACTIVE-source clearance, not merely centroid clearance.
The frozen i and receiver j are independent points of the same neutral
pair. No flow, density, derivative, desired gap or distance-ratio bound
is assumed. Actual density applications must first identify their centers.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingActiveGeometry
open Set ConfigurationField GeneralPairs

private theorem from_midpoints {D r:ℝ} {m n bi bj bl x y:Plane}
    (hD:4≤D) (hr:r≤1/4) (hSep:D≤dist m n)
    (hbi:dist bi m≤1) (hbj:dist bj m≤1) (hbl:dist bl n≤1)
    (hx:x∈Metric.closedBall bj (2*r)) (hy:y∈Metric.closedBall bl r) :
    D/4≤‖x-y‖ ∧ ‖bi-y‖≤4*‖x-y‖ := by
  have hr2:2*r≤1:=by
    calc
      _≤2*(1/4:ℝ):=mul_le_mul_of_nonneg_left hr (by norm_num)
      _≤1:=by norm_num
  have hr3:3*r≤1:=by
    calc
      _≤3*(1/4:ℝ):=mul_le_mul_of_nonneg_left hr (by norm_num)
      _≤1:=by norm_num
  have hrSum:2+3*r≤3:=by
    calc
      _≤2+1:=add_le_add le_rfl hr3
      _=3:=by norm_num
  have hxM:dist m x≤1+2*r:=(dist_triangle m bj x).trans (add_le_add
    (by simpa only [dist_comm] using hbj)
    (by simpa only [dist_comm] using Metric.mem_closedBall.mp hx))
  have hyN:dist y n≤r+1:=(dist_triangle y bl n).trans
    (add_le_add (Metric.mem_closedBall.mp hy) hbl)
  have hTriangle:D≤3+dist x y:=by
    calc
      _≤dist m n:=hSep
      _≤dist m x+dist x y+dist y n:=
        (dist_triangle m x n).trans (add_le_add le_rfl (dist_triangle x y n) |>.trans_eq (add_assoc _ _ _).symm)
      _≤(1+2*r)+dist x y+(r+1):=add_le_add (add_le_add hxM le_rfl) hyN
      _=(2+3*r)+dist x y:=by ring
      _≤3+dist x y:=add_le_add hrSum le_rfl
  have hThree:3≤(3/4:ℝ)*D:=by
    simpa only [show (3/4:ℝ)*4=3 by norm_num] using
      mul_le_mul_of_nonneg_left hD (by norm_num:0≤(3/4:ℝ))
  have hRemain:D/4+3≤D:=by
    calc
      _≤D/4+(3/4:ℝ)*D:=add_le_add le_rfl hThree
      _=D:=by ring
  have hGap:D/4≤dist x y:=(add_le_add_iff_right (3:ℝ)).mp
    (hRemain.trans (hTriangle.trans_eq (add_comm _ _)))
  have hQuarter:1≤D/4:=by
    simpa only [show (4:ℝ)/4=1 by norm_num] using
      div_le_div_of_nonneg_right hD (by norm_num:0≤(4:ℝ))
  have hOne:1≤dist x y:=hQuarter.trans hGap
  have hbiX:dist bi x≤3:=by
    calc
      _≤dist bi m+dist m x:=dist_triangle bi m x
      _≤1+(1+2*r):=add_le_add hbi hxM
      _≤1+(1+1):=add_le_add le_rfl (add_le_add le_rfl hr2)
      _=3:=by norm_num
  have hThreeDist:3≤3*dist x y:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (by norm_num:0≤(3:ℝ))
  have hRatio:dist bi y≤4*dist x y:=by
    calc
      _≤dist bi x+dist x y:=dist_triangle bi x y
      _≤3+dist x y:=add_le_add hbiX le_rfl
      _≤3*dist x y+dist x y:=add_le_add hThreeDist le_rfl
      _=4*dist x y:=by ring
  simpa only [dist_eq_norm] using And.intro hGap hRatio

theorem active_bounds (b:Configuration) {D r:ℝ} (hD:4≤D) (hQ:D≤‖q b‖)
    (hFirst:‖d₁ b‖≤2) (hSecond:‖d₂ b‖≤2) (_hr:0<r) (hrmax:r≤1/4)
    (P:Finset (Fin 4)) (hP:P={0,2}∨P={1,3})
    (i j l:Fin 4) (hi:i∈P) (hj:j∈P) (hl:l∈Finset.univ\P)
    (x y:Plane) (hx:x∈Metric.closedBall (b j) (2*r)) (hy:y∈Metric.closedBall (b l) r) :
    D/4≤‖x-y‖ ∧ ‖b i-y‖≤4*‖x-y‖ := by
  have hRegions:=SourceOutgoingPairGeometry.regions b hD hQ hFirst hSecond (r:=0) le_rfl (by norm_num)
  have hLeft (v:Fin 4) (hv:v=0∨v=2):dist (b v) (m₁ b)≤1:=by
    have hvball:b v∈Metric.closedBall (b v) (2*(0:ℝ)):=by simp
    have he:=Metric.mem_closedBall.mp (hRegions.2.2.1 v hv hvball)
    simp only [mul_zero,add_zero] at he
    exact he.trans ((div_le_div_of_nonneg_right hFirst (by norm_num:0≤(2:ℝ))).trans_eq (by norm_num))
  have hRight (v:Fin 4) (hv:v=1∨v=3):dist (b v) (m₂ b)≤1:=by
    have hvball:b v∈Metric.closedBall (b v) (2*(0:ℝ)):=by simp
    have he:=Metric.mem_closedBall.mp (hRegions.2.2.2.1 v hv hvball)
    simp only [mul_zero,add_zero] at he
    exact he.trans ((div_le_div_of_nonneg_right hSecond (by norm_num:0≤(2:ℝ))).trans_eq (by norm_num))
  have hMid:D≤dist (m₁ b) (m₂ b):=by simpa only [q,dist_eq_norm] using hQ
  rcases hP with rfl|rfl
  · have hi':i=0∨i=2:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using hi
    have hj':j=0∨j=2:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using hj
    have hl':l=1∨l=3:=by fin_cases l <;> simp_all
    exact from_midpoints hD hrmax hMid (hLeft i hi') (hLeft j hj') (hRight l hl') hx hy
  · have hi':i=1∨i=3:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using hi
    have hj':j=1∨j=3:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using hj
    have hl':l=0∨l=2:=by fin_cases l <;> simp_all
    exact from_midpoints hD hrmax (by simpa only [dist_comm] using hMid)
      (hRight i hi') (hRight j hj') (hLeft l hl') hx hy

/-- Translation and a positive physical dilation preserve the active bounds. -/
theorem scaled_active_bounds (b:Configuration) {d D r:ℝ} (hd:0<d)
    (hD:4≤D) (hQ:D≤‖q b‖) (hFirst:‖d₁ b‖≤2) (hSecond:‖d₂ b‖≤2)
    (hr:0<r) (hrmax:r≤1/4) (c:Plane)
    (P:Finset (Fin 4)) (hP:P={0,2}∨P={1,3})
    (i j l:Fin 4) (hi:i∈P) (hj:j∈P) (hl:l∈Finset.univ\P)
    (x y:Plane) (hx:x∈Metric.closedBall (c+d • b j) (2*(d*r)))
    (hy:y∈Metric.closedBall (c+d • b l) (d*r)) :
    d*(D/4)≤‖x-y‖ ∧ ‖(c+d • b i)-y‖≤4*‖x-y‖ := by
  have hImage (a:Plane) (R:ℝ):
      (fun z:Plane=>d • z) '' Metric.closedBall a R=Metric.closedBall (d • a) (d*R):=by
    simpa only [Real.norm_of_nonneg hd.le] using Metric.smul_image_closedBall hd.ne' a R
  have hx':x-c∈Metric.closedBall (d • b j) (d*(2*r)):=by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_sub]
    simpa only [Metric.mem_closedBall,dist_eq_norm,mul_left_comm d 2 r] using hx
  have hy':y-c∈Metric.closedBall (d • b l) (d*r):=by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_sub]
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hy
  rw [←hImage] at hx' hy'
  obtain ⟨x₀,hx₀,hxeq⟩:=hx'
  obtain ⟨y₀,hy₀,hyeq⟩:=hy'
  change d • x₀=x-c at hxeq
  change d • y₀=y-c at hyeq
  have hxy:x-y=d • (x₀-y₀):=by
    rw [smul_sub,hxeq,hyeq,sub_sub_sub_cancel_right]
  have hiy:(c+d • b i)-y=d • (b i-y₀):=by
    rw [smul_sub,hyeq,sub_sub_eq_add_sub,add_comm c]
  have h:=active_bounds b hD hQ hFirst hSecond hr hrmax P hP i j l hi hj hl x₀ y₀ hx₀ hy₀
  rw [hxy,hiy,norm_smul,norm_smul,Real.norm_of_nonneg hd.le]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hd.le,
    (mul_le_mul_of_nonneg_left h.2 hd.le).trans_eq (mul_left_comm d 4 _)⟩

end EulerLean.Vortex.SourceOutgoingActiveGeometry
