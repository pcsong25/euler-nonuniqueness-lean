import EulerLean.Patch.FiniteOperatorTransport
import EulerLean.Patch.HierarchyExteriorFiniteGradient

/-!
# Actual finite other-index operator material FTC

Source: PDF pages 30--32, the exact-transport identity preceding the
material estimate (4.3). ONE physical RLF transports every original tag.
All four signed components at every other index are retained with their
literal Gamma*epsilon coefficients, inclusive cutoff and original clock.

The gradient below is the ACTUAL spatial fderiv of the original finite
canonical field. Genuine current L1 and active compact off-pole tubes
first prove every component DK row integrable and the actual finite
field differentiable. The original D2K material rows are integrable on
one common conull time set. Their actual finite signed rate is L1 before
operator AC, the common interior derivative, and every-closed-time FTC.
No matrix derivative, scalar law, field jet or C1/time-infinity oracle is
an input. This calculus assembly supplies no sharp hierarchy rate bound.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorOperatorTransport
open Set Filter MeasureTheory Euler OffSourceGradientOperatorTransport
open scoped Topology

def gradient (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (a : ℝ → Plane) (t : ℝ) : Plane →L[ℝ] Plane :=
  fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)) (a t)

def rate (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (a : ℝ → Plane) (u : ℝ → Plane → Plane)
    (t : ℝ) : Plane →L[ℝ] Plane :=
  ∑ k ∈ (Finset.range (N+1)).erase n, ∑ j : Fin 4,
    (Scales.Gamma q L k * ε j) • materialRate a (μ k j) u t

/-- The same rate is literally the sum of original physical signed
material rows, including negative and zero circulation coefficients. -/
theorem rate_eq_original_rows (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (a : ℝ → Plane) (u : ℝ → Plane → Plane) (t : ℝ) :
    rate q L N n ε μ a u t = ∑ k ∈ (Finset.range (N+1)).erase n, ∑ j : Fin 4,
      ∫ y : Plane, ExteriorMaterialRate.materialDensity
        (fun z => (Scales.Gamma q L k * ε j) * μ k j t z) (a t) (deriv a t) (u t) y := by
  simp only [rate, materialRate, ExteriorMaterialRate.materialDensity, mul_smul, integral_smul]

theorem operator_transport {T : ℝ} (hT : 0 < T) (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htransport : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Plane, ‖u t y‖ ≤ U)
    (K : ℕ → Fin 4 → Set (Plane × Plane))
    (hK : ∀ k ∈ (Finset.range (N+1)).erase n, ∀ j, IsCompact (K k j))
    (hgap : ∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
      K k j ⊆ OffSourceGradientTransport.offDiagonal)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
      ∀ᵐ y ∂(volume : Measure Plane), μ k j t y ≠ 0 → (a t,y) ∈ K k j) :
    (∀ t ∈ Icc (0 : ℝ) T,
      (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
        Integrable (fun y : Plane => μ k j t y • fderiv ℝ kernel (a t-y)) volume) ∧
      HasFDerivAt (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t))
        (gradient q L N n ε μ a t) (a t)) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T),
        ∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
          Integrable (ExteriorMaterialRate.materialDensity (μ k j t) (a t) (deriv a t) (u t)) volume) ∧
      Integrable (rate q L N n ε μ a u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (gradient q L N n ε μ a) 0 T ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        HasDerivAt (gradient q L N n ε μ a) (rate q L N n ε μ a u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        gradient q L N n ε μ a t = gradient q L N n ε μ a 0 + ∫ s in 0..t, rate q L N n ε μ a u s := by
  let s : Finset ℕ := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ s) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hSingle (k : ℕ) (hk : k ∈ s) (j : Fin 4) :=
    OffSourceGradientOperatorTransport.operator_transport hT (hK k hk j) (hgap k hk j) ha hflow
      (htransport k (hkN k hk) j) (h1 k (hkN k hk) j) (hc k (hkN k hk) j)
      (hμ k (hkN k hk) j) hu hU hspeed (fun t ht => hTube t ht k hk j)
  let G (k : ℕ) (j : Fin 4) (t : ℝ) := (Scales.Gamma q L k * ε j) • gradientMoment a (μ k j) t
  let R (k : ℕ) (j : Fin 4) (t : ℝ) := (Scales.Gamma q L k * ε j) • materialRate a (μ k j) u t
  have hWeighted (k : ℕ) (hk : k ∈ s) (j : Fin 4) :
      Integrable (R k j) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (G k j) 0 T ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T), HasDerivAt (G k j) (R k j t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, G k j t = G k j 0 + ∫ r in 0..t, R k j r := by
    have h := (hSingle k hk j).2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert! h.1.smul (Scales.Gamma q L k * ε j) using 1
    · exact h.2.1.const_smul (Scales.Gamma q L k * ε j)
    · exact h.2.2.1.mono (fun t ht => by
        convert! ht.const_smul (Scales.Gamma q L k * ε j) using 1)
    · intro t ht
      dsimp only [G,R]
      rw [h.2.2.2 t ht, smul_add, intervalIntegral.integral_smul]
  have hInner (k : ℕ) (hk : k ∈ s) := FiniteOperatorTransport.sum_laws Finset.univ hT.le (G k) (R k)
    (fun j _ => (hWeighted k hk j).1) (fun j _ => (hWeighted k hk j).2.1)
    (fun j _ => (hWeighted k hk j).2.2.1) (fun j _ => (hWeighted k hk j).2.2.2)
  have hAll := FiniteOperatorTransport.sum_laws s hT.le
    (fun k t => ∑ j : Fin 4, G k j t) (fun k t => ∑ j : Fin 4, R k j t)
    (fun k hk => (hInner k hk).1) (fun k hk => (hInner k hk).2.1)
    (fun k hk => (hInner k hk).2.2.1) (fun k hk => (hInner k hk).2.2.2)
  have hSpatial (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasFDerivAt (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t))
        (∑ k ∈ s, ∑ j : Fin 4, G k j t) (a t) := by
    have hSource (k : ℕ) (hk : k ∈ s) (j : Fin 4) :
        HasFDerivAt (canonicalVelocity (μ k j t)) (gradientMoment a (μ k j) t) (a t) := by
      have hcur : Integrable (μ k j t) volume := by
        have hi := (hflow.inverse_at t ht).inverse_measurePreserving.integrable_comp_of_integrable
          (h1 k (hkN k hk) j)
        have he : μ k j t =ᵐ[volume] μ₀ k j ∘ Y t :=
          ((hflow.inverse_at t ht).transport_iff (μ k j t) (μ₀ k j)).mp
            (htransport k (hkN k hk) j t ht)
        exact hi.congr he.symm
      obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap (hK k hk j) (hgap k hk j)
      have hsep : ∀ᵐ y ∂(volume : Measure Plane), μ k j t y ≠ 0 → d ≤ ‖a t-y‖ :=
        (hTube t ht k hk j).mono (fun y hy hn => hKd (a t,y) (hy hn))
      have hD := (OffSourceKernelIntegral.hasFDerivAt hcur aemeasurable_id hd hsep).2.2
      rw [gradientMoment_eq_fderiv hcur hd hsep]
      exact hD.differentiableAt.hasFDerivAt
    have heField : HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t) =
        ∑ k ∈ s, ∑ j : Fin 4, (Scales.Gamma q L k * ε j) • canonicalVelocity (μ k j t) := by
      funext z
      simp only [HierarchyExteriorFiniteGradient.field,s,Finset.sum_apply,Pi.smul_apply]
    rw [heField]
    exact HasFDerivAt.sum (fun k hk => HasFDerivAt.sum (fun j (_ : j ∈ Finset.univ) =>
      (hSource k hk j).const_smul (Scales.Gamma q L k * ε j)))
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      gradient q L N n ε μ a t = ∑ k ∈ s, ∑ j : Fin 4, G k j t := (hSpatial t ht).fderiv
  have hRows : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T), ∀ k ∈ s, ∀ j : Fin 4,
      Integrable (ExteriorMaterialRate.materialDensity (μ k j t) (a t) (deriv a t) (u t)) volume :=
    (eventually_all_finset s).mpr (fun k hk => eventually_all.mpr (fun j => (hSingle k hk j).2.1))
  refine ⟨?_,hRows,hAll.1,TransportMoment.absolutelyContinuousOnInterval_congr hAll.2.1 ?_,?_,?_⟩
  · intro t ht
    exact ⟨fun k hk j => (hSingle k hk j).1 t ht, (hSpatial t ht).differentiableAt.hasFDerivAt⟩
  · intro t ht
    exact (hEq t (by simpa only [uIcc_of_le hT.le] using ht)).symm
  · filter_upwards [hAll.2.2.1,ae_restrict_mem measurableSet_Ioo] with t hd ht
    apply hd.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact hEq r hr
  · intro t ht
    rw [hEq t ht,hEq 0 ⟨le_rfl,hT.le⟩]
    exact hAll.2.2.2 t ht

end EulerLean.Patch.HierarchyExteriorOperatorTransport
