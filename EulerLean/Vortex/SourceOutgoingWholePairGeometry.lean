import EulerLean.Vortex.SourceOutgoingPairGeometry

/-!
# Active companion clearance on an ENTIRE convex neutral-pair region

Source PDF31--32,41--42. The midpoint-centered closed ball of radius
1+2r contains BOTH own doubled receiving balls. Its ENTIRE convex region,
including the connecting segments, has genuine active-source clearance
D/4 and the frozen-observer distance factor4. The source core radius r
is included in the midpoint triangle. All frozen/receiving labels remain
independent; no point-only or union-only substitute for this region is used.

No flow, density, derivative, exterior cap, MVT or time regularity is
assumed or claimed. Actual density applications must identify centroids
and carriers separately. Frozen earlier geometry files remain unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingWholePairGeometry
open Set ConfigurationField GeneralPairs

def pairMidpoint (b:Configuration) (P:Finset (Fin 4)):Plane :=
  if P={0,2} then m₁ b else m₂ b

def region (b:Configuration) (P:Finset (Fin 4)) (r:ℝ):Set Plane :=
  Metric.closedBall (pairMidpoint b P) (1+2*r)

private theorem whole_active {D r:ℝ} {m n bi bl x y:Plane}
    (hD:4≤D) (hr:r≤1/4) (hSep:D≤dist m n)
    (hbi:dist bi m≤1) (hbl:dist bl n≤1)
    (hx:x∈Metric.closedBall m (1+2*r)) (hy:y∈Metric.closedBall bl r) :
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
  have hxM:dist m x≤1+2*r:=by
    simpa only [dist_comm] using Metric.mem_closedBall.mp hx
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

theorem regions (b:Configuration) {D r:ℝ} (hD:4≤D) (hQ:D≤‖q b‖)
    (hFirst:‖d₁ b‖≤2) (hSecond:‖d₂ b‖≤2) (_hr:0<r) (hrmax:r≤1/4)
    (P:Finset (Fin 4)) (hP:P={0,2}∨P={1,3}) :
    Convex ℝ (region b P r) ∧
    (∀j∈P,Metric.closedBall (b j) (2*r)⊆region b P r) ∧
    ∀i∈P,∀l∈Finset.univ\P,∀x∈region b P r,∀y∈Metric.closedBall (b l) r,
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
  obtain ⟨n,hOwn,hOther,hBetween⟩:∃n:Plane,
      (∀j∈P,dist (b j) (pairMidpoint b P)≤1) ∧
      (∀l∈Finset.univ\P,dist (b l) n≤1) ∧ D≤dist (pairMidpoint b P) n:=by
    rcases hP with rfl|rfl
    · refine ⟨m₂ b,?_,?_,?_⟩
      · intro j hj
        simpa [pairMidpoint] using hLeft j (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hj)
      · intro l hl
        have hl':l=1∨l=3:=by fin_cases l <;> simp_all
        exact hRight l hl'
      · simpa [pairMidpoint] using hMid
    · have hne:({1,3}:Finset (Fin 4))≠{0,2}:=by decide
      refine ⟨m₁ b,?_,?_,?_⟩
      · intro j hj
        simp only [pairMidpoint,if_neg hne]
        exact hRight j (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hj)
      · intro l hl
        have hl':l=0∨l=2:=by fin_cases l <;> simp_all
        exact hLeft l hl'
      · simpa only [pairMidpoint,if_neg hne,dist_comm] using hMid
  refine ⟨convex_closedBall _ _,?_,?_⟩
  · intro j hj
    apply Metric.closedBall_subset_closedBall'
    exact (add_le_add le_rfl (hOwn j hj)).trans_eq (add_comm _ _)
  · intro i hi l hl x hx y hy
    exact whole_active hD hrmax hBetween (hOwn i hi) (hOther l hl) hx hy

/-- The full physical region is translated and positively dilated. -/
theorem scaled_regions (b:Configuration) {d D r:ℝ} (hd:0<d)
    (hD:4≤D) (hQ:D≤‖q b‖) (hFirst:‖d₁ b‖≤2) (hSecond:‖d₂ b‖≤2)
    (hr:0<r) (hrmax:r≤1/4) (c:Plane)
    (P:Finset (Fin 4)) (hP:P={0,2}∨P={1,3}) :
    let S:=Metric.closedBall (c+d • pairMidpoint b P) (d*(1+2*r))
    Convex ℝ S ∧
    (∀j∈P,Metric.closedBall (c+d • b j) (2*(d*r))⊆S) ∧
    ∀i∈P,∀l∈Finset.univ\P,∀x∈S,∀y∈Metric.closedBall (c+d • b l) (d*r),
      d*(D/4)≤‖x-y‖ ∧ ‖(c+d • b i)-y‖≤4*‖x-y‖ := by
  dsimp only
  have h:=regions b hD hQ hFirst hSecond hr hrmax P hP
  have hImage (a:Plane) (R:ℝ):
      (fun z:Plane=>d • z) '' Metric.closedBall a R=Metric.closedBall (d • a) (d*R):=by
    simpa only [Real.norm_of_nonneg hd.le] using Metric.smul_image_closedBall hd.ne' a R
  have hPull (a z:Plane) (R:ℝ)
      (hz:z∈Metric.closedBall (c+d • a) (d*R)):
      ∃z₀∈Metric.closedBall a R,d • z₀=z-c:=by
    have hz':z-c∈Metric.closedBall (d • a) (d*R):=by
      rw [Metric.mem_closedBall,dist_eq_norm,sub_sub]
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    rw [←hImage] at hz'
    exact hz'
  refine ⟨convex_closedBall _ _,?_,?_⟩
  · intro j hj x hx
    have hx':x∈Metric.closedBall (c+d • b j) (d*(2*r)):=by
      simpa only [mul_left_comm d 2 r] using hx
    obtain ⟨x₀,hx₀,hxeq⟩:=hPull (b j) x (2*r) hx'
    have hm:=Metric.mem_closedBall.mp (h.2.1 j hj hx₀)
    rw [Metric.mem_closedBall,dist_eq_norm]
    rw [dist_eq_norm] at hm
    have he:x-(c+d • pairMidpoint b P)=d • (x₀-pairMidpoint b P):=by
      rw [sub_add_eq_sub_sub,←hxeq,smul_sub]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left hm hd.le
  · intro i hi l hl x hx y hy
    obtain ⟨x₀,hx₀,hxeq⟩:=hPull (pairMidpoint b P) x (1+2*r) hx
    obtain ⟨y₀,hy₀,hyeq⟩:=hPull (b l) y r hy
    have hh:=h.2.2 i hi l hl x₀ hx₀ y₀ hy₀
    have hxy:x-y=d • (x₀-y₀):=by
      rw [smul_sub,hxeq,hyeq,sub_sub_sub_cancel_right]
    have hiy:(c+d • b i)-y=d • (b i-y₀):=by
      rw [smul_sub,hyeq,sub_sub_eq_add_sub,add_comm c]
    rw [hxy,hiy,norm_smul,norm_smul,Real.norm_of_nonneg hd.le]
    exact ⟨mul_le_mul_of_nonneg_left hh.1 hd.le,
      (mul_le_mul_of_nonneg_left hh.2 hd.le).trans_eq (mul_left_comm d 4 _)⟩

end EulerLean.Vortex.SourceOutgoingWholePairGeometry
