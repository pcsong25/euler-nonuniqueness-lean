import EulerLean.Patch.ActualCoarseAlignedCenterPreliminaryPayment
import EulerLean.Foundation.InteriorRightSlopeIntegral

/-! Source51–52: numerical graph row on the SAME actual Phi/G and
original receiver clock, before integrating its genuine finite maximum. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseGraphPayment
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

def graph (q L κ Λ : ℝ) {n : ℕ} (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (k : Fin n) (i : Fin 4) (t : ℝ) : ℝ :=
  wienerNorm (κ/2-Λ*(t/tau q L k)) 1 (coefficients (weight (κ/4) 1)
    (G k i 0 ((t/tau q L k)/(eta q L k)^2)-G k i 1 ((t/tau q L k)/(eta q L k)^2)))

def feedback (C Cy σ : ℝ) : ℝ := C*(5+4*Cy)*(1+768/σ^3+67584/σ^4+22528)

def price (q L C Cy σ Cc Cv : ℝ) (n : ℕ) (E F Tail : ℝ) : ℝ :=
  feedback C Cy σ*(tau q L n/tau q L (n-1)+tau q L n*h L^beta q)*E+
    64*C*Cc*(positionRatio q L n)^3*F+22528*C*Cv*(eta q L n)^2+C*Tail

theorem eventually_feedback {q C Cy σ ε : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ C)
    (hCy : 0 ≤ Cy) (hσ : 0 < σ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, 1 ≤ n →
      feedback C Cy σ*(tau q L n/tau q L (n-1)+tau q L n*h L^beta q) < ε := by
  have hAll := ActualCoarsePatchFeedback.eventually_feedback hq
    (show 0 ≤ feedback C Cy σ by unfold feedback; positivity) hε
  filter_upwards [hAll] with L hL
  intro n hn
  exact hL (n-1) n (by omega)

private theorem scalar_payment {C Cy σ Cc Cv x X y p e E F Q V B Tail : ℝ}
    (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hσ : 0 < σ)
    (hX : 0 ≤ X) (hy : 0 ≤ y) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hx : x ≤ X) (hQ : Q ≤ 4*Cc*F) (hV : V ≤ 16*Cv) (hB : B ≤ Tail) :
    C*(((1+768/σ^3+67584/σ^4)*x+22528*y)*((5+4*Cy)*E)+
      16*p^3*Q+1408*e^2*V+B) ≤
    feedback C Cy σ*(X+y)*E+64*C*Cc*p^3*F+22528*C*Cv*e^2+C*Tail := by
  let A := 1+768/σ^3+67584/σ^4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h0 := mul_le_mul_of_nonneg_left hx (show 0 ≤ C*A*(5+4*Cy)*E by positivity)
  have h1 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ C*16*p^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hV (show 0 ≤ C*1408*e^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hB hC
  have h4 : 0 ≤ C*(5+4*Cy)*(A*y+22528*X)*E := by positivity
  dsimp only [A,feedback] at *
  nlinarith only [h0,h1,h2,h3,h4]

/-- Terminal graph norms are identified only inside the available closed
interval. Positive increments stay there eventually; no future graph or
right endpoint jet is required. -/
theorem at_time {q L T κ Λ σ τStar C Cy Cc Cv Tail : ℝ} {n : ℕ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hσ : 0 < σ)
    (hC : 0 ≤ C) (hCy : 0 ≤ Cy)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hGraph : HierarchyQuietSelectedLowerGraphSlopeC1.GraphSlopeData q L T κ Λ σ τStar C Cy N μ n Φ G)
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hTail : ActualCoarseAlignedCenterPreliminaryPayment.tail q L t N n μ 16 96 ≤ Tail)
    (k : Fin n) (i : Fin 4) :
    ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
      tau q L n*(graph q L κ Λ G k i (t+v)-graph q L κ Λ G k i t)/v ≤
      price q L C Cy σ Cc Cv n (coordinateMaximum q L κ Λ μ n Φ G t)
        ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
          actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ Tail+ε := by
  have htC := Ioo_subset_Icc_self ht
  have hNow : ∀ j : Fin n, t/tau q L j ≤ τStar := fun j =>
    (div_le_div_of_nonneg_right ht.2.le (tau_pos q L j).le).trans (hClock j)
  have hRaw := hGraph t htC hNow k i
  have hQ := (hFine t htC).2.2.2.2.2.2
  have hV : HierarchyNthSourceGradientClock.varianceFactor q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t) ≤ 16*Cv := by
    unfold HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hRatio : tau q L n/tau q L k ≤ tau q L n/tau q L (n-1) :=
    div_le_div_of_nonneg_left (tau_pos q L n).le (tau_pos q L (n-1))
      (HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hL).le (Nat.le_pred_of_lt k.isLt))
  have hPay := scalar_payment (C:=C) (Cy:=Cy) (σ:=σ) (Cc:=Cc) (Cv:=Cv)
    (x:=tau q L n/tau q L k) (X:=tau q L n/tau q L (n-1)) (y:=tau q L n*h L^beta q)
    (p:=positionRatio q L n) (e:=eta q L n) (E:=coordinateMaximum q L κ Λ μ n Φ G t)
    hC hCy hσ (div_pos (tau_pos q L n) (tau_pos q L (n-1))).le
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (positionRatio_pos q L n).le
    (by unfold coordinateMaximum; positivity) hRatio hQ hV hTail
  let modes := fun s => coefficients (weight (κ/4) 1)
    (G k i 0 (s/(eta q L k)^2)-G k i 1 (s/(eta q L k)^2))
  have hEq (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) :
      WienerTerminalDini.terminalNorm κ Λ (κ/2) (min (T/tau q L k) τStar) 1 modes (u/tau q L k)=
      graph q L κ Λ G k i u := by
    rw [WienerTerminalDini.terminalNorm_eq (le_min
      (div_le_div_of_nonneg_right hu.2 (tau_pos q L k).le)
      ((div_le_div_of_nonneg_right hu.2 (tau_pos q L k).le).trans (hClock k)))]
    unfold graph
    congr 1
    ring
  have hNear : ∀ᶠ v : ℝ in 𝓝[>] 0, v < T-t :=
    (show ∀ᶠ v : ℝ in 𝓝 (0:ℝ), v < T-t from Iio_mem_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds
  intro ε hε
  filter_upwards [hRaw ε hε,hNear,self_mem_nhdsWithin] with v hv hNear hv0
  change 0 < v at hv0
  rw [hEq (t+v) ⟨by linarith only [ht.1,hv0],by linarith only [hNear]⟩,hEq t htC] at hv
  have hPay' := hPay
  simp only [ActualCoarseAlignedCenterPreliminaryPayment.tail,Fin.sum_univ_two,
    HierarchyQuietSelectedNeutralUpperC1.impulse,HierarchyQuietSelectedNeutralUpperC1.groupedCost,
    SourceRigidResidual.mean,Vortex.centroid,add_assoc] at hPay'
  have hNew := add_le_add hPay' (show ε ≤ ε from le_rfl)
  simp only [Vortex.centroid,add_assoc,mul_assoc] at hNew hv
  simpa only [price,add_assoc,mul_assoc] using hv.trans hNew


/-- Literal finite maximum, including the empty coarse index set. -/
def maximum (q L κ Λ : ℝ) {n : ℕ} (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) (t : ℝ) : ℝ :=
  ((Finset.univ.sup (fun ki : Fin n × Fin 4 => Real.toNNReal (graph q L κ Λ G ki.1 ki.2 t)) : NNReal) : ℝ)

/-- Genuine same-history graph rows imply the closed ALL-subinterval
integral inequality. Continuity comes from the actual source3.4 graphs;
there is no maximum slope, AC, or comparison conclusion among the inputs. -/
theorem maximum_integral {q L T κ Λ σ τStar C Cy Cc Cv J R M Cd : ℝ} {n : ℕ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hκ : 0 < κ) (hσ : 0 < σ)
    (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCc : 0 ≤ Cc) (hCv : 0 ≤ Cv)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hGraph : HierarchyQuietSelectedLowerGraphSlopeC1.GraphSlopeData q L T κ Λ σ τStar C Cy N μ n Φ G)
    (hDonor : ∀ (j : Fin n) (i : Fin 4),
      HierarchyMatchedLowerGradientBoundC1.DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ)
        (J:=J) (R:=R) (M:=M) (C:=Cd) (τStar:=τStar) hκ N ConfigurationField.strength μ j i (G j i))
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (hClosed : HierarchyQuietSelectedCommonProjectionsC1.ClosedParameterData q L T n μ Φ)
    (hE : ContinuousOn (coordinateMaximum q L κ Λ μ n Φ G) (Icc (0:ℝ) T))
    (hClock : ∀ j : Fin n, T/tau q L j ≤ τStar)
    (Tail : ℝ → ℝ) (hTailC : ContinuousOn Tail (Icc (0:ℝ) T))
    (hTail0 : ∀ t ∈ Ioo (0:ℝ) T, 0 ≤ Tail t)
    (hTail : ∀ t ∈ Ioo (0:ℝ) T, ActualCoarseAlignedCenterPreliminaryPayment.tail q L t N n μ 16 96 ≤ Tail t)
    (hVar : ∀ t ∈ Ioo (0:ℝ) T, ∀ h : Fin 2,
      (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2) :
    let P := fun t => price q L C Cy σ Cc Cv n (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ (Tail t)
    ContinuousOn P (Icc (0:ℝ) T) ∧ ContinuousOn (maximum q L κ Λ G) (Icc (0:ℝ) T) ∧
    ∀ a ∈ Icc (0:ℝ) T, ∀ b ∈ Icc a T,
      IntervalIntegrable (fun t => P t/tau q L n) volume a b ∧
      maximum q L κ Λ G b ≤ maximum q L κ Λ G a+∫ t in a..b, P t/tau q L n := by
  dsimp only
  let P := fun t => price q L C Cy σ Cc Cv n (coordinateMaximum q L κ Λ μ n Φ G t)
    ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ (Tail t)
  have hPC : ContinuousOn P (Icc (0:ℝ) T) := by
    have hFC := (hClosed (Fin.last n)).2.2.1.norm
    dsimp only [P,price]
    fun_prop
  have hNN : ContinuousOn (fun t => Finset.univ.sup
      (fun ki : Fin n × Fin 4 => Real.toNNReal (graph q L κ Λ G ki.1 ki.2 t))) (Icc (0:ℝ) T) := by
    apply ContinuousOn.finset_sup_apply
    intro ki _
    exact continuous_real_toNNReal.comp_continuousOn
      (ActualCoarseCoordinateContinuity.graph_norm hκ N μ G hDonor hClock ki.1 ki.2)
  have hWC : ContinuousOn (maximum q L κ Λ G) (Icc (0:ℝ) T) :=
    continuous_subtype_val.comp_continuousOn hNN
  have hτ : 0 < tau q L n := tau_pos q L n
  have hRate (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) :
      ∀ ε > 0, ∀ᶠ v : ℝ in 𝓝[>] 0,
        (maximum q L κ Λ G (t+v)-maximum q L κ Λ G t)/v ≤ P t/tau q L n+ε := by
    have hPrice0 : 0 ≤ P t := by
      have hE0 : 0 ≤ coordinateMaximum q L κ Λ μ n Φ G t := by unfold coordinateMaximum; positivity
      have hP0 := (positionRatio_pos q L n).le
      have hη0 := (eta_pos q L n).le
      have hτ0 := hτ.le
      have hRatio0 := (div_pos hτ (tau_pos q L (n-1))).le
      have hA0 := mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le (beta q))
      have ht0 := hTail0 t ht
      dsimp only [P,price,feedback]
      positivity
    have hRows (ki : Fin n × Fin 4) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ v : ℝ in 𝓝[>] 0,
          (graph q L κ Λ G ki.1 ki.2 (t+v)-graph q L κ Λ G ki.1 ki.2 t)/v ≤ P t/tau q L n+ε := by
      filter_upwards [at_time hq hL hσ hC hCy N μ Φ G hGraph hFine hClock t ht
        (hVar t ht) (hTail t ht) ki.1 ki.2 (tau q L n*ε) (mul_pos hτ hε)] with v hv
      have hv' : tau q L n*((graph q L κ Λ G ki.1 ki.2 (t+v)-graph q L κ Λ G ki.1 ki.2 t)/v) ≤
          P t+tau q L n*ε := by simpa only [P,mul_div_assoc] using hv
      calc
        _ ≤ (P t+tau q L n*ε)/tau q L n := (le_div_iff₀ hτ).mpr (by nlinarith only [hv'])
        _ = P t/tau q L n+ε := by field_simp
    exact FinitePositiveMaximumDini.common_bound
      (fun ki : Fin n × Fin 4 => graph q L κ Λ G ki.1 ki.2) t (P t/tau q L n)
      (div_nonneg hPrice0 hτ.le) hRows
  refine ⟨hPC,hWC,?_⟩
  intro a ha b hb
  have hSub : Icc a b ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 hb.2
  have hRC := (hPC.div_const (tau q L n)).mono hSub
  refine ⟨hRC.intervalIntegrable_of_Icc hb.1,?_⟩
  exact InteriorRightSlopeIntegral.bound hb.1 (hWC.mono hSub) hRC
    (fun t ht => hRate t ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩) b ⟨hb.1,le_rfl⟩

end EulerLean.Patch.ActualCoarseGraphPayment
