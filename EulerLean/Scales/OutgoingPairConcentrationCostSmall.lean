import EulerLean.Scales.Hierarchy

/-!
# One outgoing section and one scale threshold for the literal pair cost

Source PDF23--25,31--32,41--42. The exact actual outgoing cost has a
companion term decaying in K and a remote term decaying in the SAME L.
Choose K BEFORE the caller's L lower bound, then ONE threshold works for
EVERY larger K and L. Existing scale margins can therefore be retained
by increasing L. No index, cutoff, flow, variance constant, phase,
coefficient bound, concentration or stopped continuation is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.OutgoingPairConcentrationCostSmall
open Filter
open scoped Topology

/-- The literal bound produced by actual outgoing pair cost152. -/
def cost (q L ap c K : ℝ) : ℝ :=
  2*((67360+6144/ap+16384)/(c^6*K))+
    2*((64+131072/c+256+256^2)*h L^beta q)

/-- K is chosen before ANY later L lower bound. Every larger value of
both parameters preserves the strict target inequality. -/
theorem exists_threshold {q ap c δcost : ℝ} (hq : 3≤q)
    (_hap : 0<ap) (hc : 0<c) (hTarget : 0<δcost) (Kmin : ℝ) :
    ∃K₀:ℝ, max 1 Kmin≤K₀ ∧ ∀Lbase:ℝ,
      ∃L₀:ℝ, Lbase≤L₀ ∧ 0≤L₀ ∧
        ∀K:ℝ, K₀≤K→∀L:ℝ, L₀≤L→cost q L ap c K<δcost := by
  let A : ℝ := 67360+6144/ap+16384
  let B : ℝ := 64+131072/c+256+256^2
  let K₀ : ℝ := max (max 1 Kmin) (4*A/(c^6*δcost))
  have hc6 : 0<c^6 := pow_pos hc 6
  have hDecay : Tendsto (fun L:ℝ=>2*(B*h L^beta q)) atTop (𝓝 0) := by
    have he : Tendsto (fun L:ℝ=>Real.exp (-beta q*L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (beta_pos hq))).mpr tendsto_id)
    have hh : Tendsto (fun L:ℝ=>2*(B*Real.exp (-beta q*L))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (he.const_mul B).const_mul 2
    convert hh using 1
    funext L
    rw [h,←Real.exp_mul]
    congr 3
    ring
  refine ⟨K₀,le_max_left _ _,?_⟩
  intro Lbase
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds (half_pos hTarget)))
  refine ⟨max (max Lbase a) 0,(le_max_left _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro K hK L hL
  have hKpos : 0<K := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((le_max_left 1 Kmin).trans ((le_max_left _ _).trans hK))
  have hLower : 4*A≤K*(c^6*δcost) :=
    (div_le_iff₀ (mul_pos hc6 hTarget)).mp ((le_max_right _ _).trans hK)
  have hComp : 2*(A/(c^6*K))≤δcost/2 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hc6 hKpos)).mpr
    calc
      2*A=(1/2:ℝ)*(4*A) := by ring
      _≤(1/2:ℝ)*(K*(c^6*δcost)) := mul_le_mul_of_nonneg_left hLower (by norm_num)
      _=(δcost/2)*(c^6*K) := by ring
  have hRemote : 2*(B*h L^beta q)<δcost/2 :=
    ha L ((le_max_right Lbase a).trans ((le_max_left _ _).trans hL))
  exact (add_lt_add_of_le_of_lt hComp hRemote).trans_eq (add_halves δcost)

end EulerLean.Scales.OutgoingPairConcentrationCostSmall
