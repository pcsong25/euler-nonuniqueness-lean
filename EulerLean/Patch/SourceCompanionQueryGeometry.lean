import EulerLean.Patch.SourceCanonicalCompanionSharp

/-! True physical query geometry for the signed companion material estimate. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceCompanionQueryGeometry
open Set Filter MeasureTheory Euler Vortex GeneralPairs
open SourceCanonicalCompanionSharp

private theorem tag_mem (p i:Fin 2) : tag p i∈pair p:=by
  fin_cases p <;> fin_cases i <;> decide

/-- Keep the actual midpoint distance in every cross-pair estimate. -/
theorem cross_gap (b:ConfigurationField.Configuration) {d ell:ℝ}
    (h1:‖d₁ b‖≤2*d) (h2:‖d₂ b‖≤2*d) (hQ:ell≤‖GeneralPairs.q b‖)
    (p:Fin 2) {j l:Fin 4} (hj:j∈pair p) (hl:l∈Finset.univ\pair p) :
    ell-2*d≤‖b j-b l‖:=by
  have hm : ‖(d₁ b-d₂ b)/2‖≤2*d:=by
    rw [norm_div];norm_num only [Complex.norm_two]
    linarith only [norm_sub_le (d₁ b) (d₂ b),h1,h2]
  have hp : ‖(d₁ b+d₂ b)/2‖≤2*d:=by
    rw [norm_div];norm_num only [Complex.norm_two]
    linarith only [norm_add_le (d₁ b) (d₂ b),h1,h2]
  have hs (v:Plane) (hv:‖v‖≤2*d) : ell-2*d≤‖GeneralPairs.q b+v‖ ∧ ell-2*d≤‖GeneralPairs.q b-v‖:=by
    have ha:=norm_sub_le (GeneralPairs.q b+v) v
    have hb:=norm_add_le (GeneralPairs.q b-v) v
    rw [add_sub_cancel_right] at ha
    rw [sub_add_cancel] at hb
    constructor <;> linarith only [ha,hb,hQ,hv]
  have h01 : ell-2*d≤‖b 0-b 1‖:=by
    convert! (hs _ hm).1 using 2;unfold GeneralPairs.q m₁ m₂ d₁ d₂;ring
  have h03 : ell-2*d≤‖b 0-b 3‖:=by
    convert! (hs _ hp).1 using 2;unfold GeneralPairs.q m₁ m₂ d₁ d₂;ring
  have h21 : ell-2*d≤‖b 2-b 1‖:=by
    convert! (hs _ hp).2 using 2;unfold GeneralPairs.q m₁ m₂ d₁ d₂;ring
  have h23 : ell-2*d≤‖b 2-b 3‖:=by
    convert! (hs _ hm).2 using 2;unfold GeneralPairs.q m₁ m₂ d₁ d₂;ring
  fin_cases p
  · change j∈({0,2}:Finset (Fin 4)) at hj
    change l∈Finset.univ\({0,2}:Finset (Fin 4)) at hl
    rw [show Finset.univ\({0,2}:Finset (Fin 4))={1,3} by decide] at hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj hl
    rcases hj with rfl|rfl <;> rcases hl with rfl|rfl
    · exact h01
    · exact h03
    · exact h21
    · exact h23
  · change j∈({1,3}:Finset (Fin 4)) at hj
    change l∈Finset.univ\({1,3}:Finset (Fin 4)) at hl
    rw [show Finset.univ\({1,3}:Finset (Fin 4))={0,2} by decide] at hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj hl
    rcases hj with rfl|rfl <;> rcases hl with rfl|rfl <;> rw [norm_sub_rev]
    · exact h01
    · exact h21
    · exact h03
    · exact h23

/-- Honest core geometry yields ALL active material gaps, with independent
frozen and receiving labels. No kernel derivative or field cap is an input. -/
theorem at_query (ρ:Fin 4→Plane→ℝ) (b:ConfigurationField.Configuration)
    {d ell s:ℝ} (hd:0<d) (hfar:4*d≤ell) (_hs:0≤s) (hsmax:s≤3*d/128)
    (h1:‖d₁ b‖≤2*d) (h2:‖d₂ b‖≤2*d) (hQ:ell≤‖GeneralPairs.q b‖)
    (hCent:∀i j:Fin 4,j≠i→(3/4:ℝ)*d≤‖b i-b j‖)
    (hCar:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (b i) s→ρ i y=0)
    (p i j:Fin 2) (x:Plane) (hx:x∈Metric.closedBall (b (tag p j)) (d/4)) :
    (∀l∈(pair p).erase (tag p i),(3/8:ℝ)*d≤‖b (tag p i)-b l‖) ∧
    (∀l∈Finset.univ\pair p,∀ᵐy∂(volume:Measure Plane),ρ l y≠0→(3/8:ℝ)*d≤‖b (tag p i)-y‖) ∧
    (∀l∈Finset.univ\pair p,∀ᵐy∂(volume:Measure Plane),ρ l y≠0→
      ∀k∈Finset.univ.erase l,∀ᵐz∂(volume:Measure Plane),ρ k z≠0→(3/8:ℝ)*d≤‖y-z‖) ∧
    (∀l∈Finset.univ\pair p,∀ᵐy∂(volume:Measure Plane),ρ l y≠0→ell/4≤‖x-y‖) ∧
    (∀l∈Finset.univ\pair p,∀ᵐy∂(volume:Measure Plane),ρ l y≠0→
      ‖b (tag p i)-y‖≤4*‖x-y‖) := by
  have hActive (l:Fin 4):∀ᵐy∂(volume:Measure Plane),ρ l y≠0→‖y-b l‖≤s:=by
    filter_upwards [hCar l] with y hy hn
    have hm : y∈Metric.closedBall (b l) s:=by_contra fun hout=>hn (hy hout)
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hm
  have hQuery : ‖x-b (tag p j)‖≤d/4:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
  have hSame : ‖b (tag p i)-b (tag p j)‖≤2*d:=by
    fin_cases i <;> fin_cases j
    · simpa only [sub_self,norm_zero] using (mul_pos (by norm_num: (0:ℝ)<2) hd).le
    · fin_cases p
      · exact h1
      · exact h2
    · rw [norm_sub_rev]
      fin_cases p
      · exact h1
      · exact h2
    · simpa only [sub_self,norm_zero] using (mul_pos (by norm_num: (0:ℝ)<2) hd).le
  have hgap (l:Fin 4) (hl:l∈Finset.univ\pair p) :
      ∀ᵐy∂(volume:Measure Plane),ρ l y≠0→ell/4≤‖x-y‖:=by
    filter_upwards [hActive l] with y hy hn
    have hc:=cross_gap b h1 h2 hQ p (tag_mem p j) hl
    have ht:=dist_triangle4 (b (tag p j)) x y (b l)
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev (b (tag p j)) x] at ht
    linarith only [hc,ht,hQuery,hy hn,hfar,hsmax,hd]
  refine ⟨?_,?_,?_,hgap,?_⟩
  · intro l hl
    have hh:=hCent (tag p i) l (Finset.mem_erase.mp hl).1
    linarith only [hh,hd]
  · intro l hl
    have hne : l≠tag p i:=by intro he;subst l;exact (Finset.mem_sdiff.mp hl).2 (tag_mem p i)
    filter_upwards [hActive l] with y hy hn
    have hh:=hCent (tag p i) l hne
    have ht:=norm_sub_le_norm_sub_add_norm_sub (b (tag p i)) y (b l)
    linarith only [hh,ht,hy hn,hsmax,hd]
  · intro l _
    filter_upwards [hActive l] with y hy hn
    intro k hk
    filter_upwards [hActive k] with z hz hnz
    have hh:=hCent l k (Finset.mem_erase.mp hk).1
    have ht:=dist_triangle4 (b l) y z (b k)
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev (b l) y] at ht
    linarith only [hh,ht,hy hn,hz hnz,hsmax,hd]
  · intro l hl
    filter_upwards [hgap l hl] with y hy hn
    have hxy:=hy hn
    have ht:=norm_sub_le_norm_sub_add_norm_sub (b (tag p i)) x y
    have hb:=norm_sub_le_norm_sub_add_norm_sub (b (tag p i)) (b (tag p j)) x
    rw [norm_sub_rev (b (tag p j)) x] at hb
    linarith only [hxy,ht,hb,hSame,hQuery,hfar,hd]

end EulerLean.Patch.SourceCompanionQueryGeometry
