import EulerLean.Patch.BootstrapMaterialRadius
import EulerLean.Scales.SourceEtaSmall

/-! The physical support guard follows from the literal improved patch
quantity on the original full-age clock. Its numerical threshold is
uniform before every cutoff, history, level and physical time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPhysicalCoreMargin
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapMaterialRadius
open scoped Topology

/-- The two literal radius formulas agree on every original closed time. -/
theorem radius_eq {q L t:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (ht:t∈Icc (0:ℝ) 1):
    BootstrapPatchQuantity.supportRadius (tags h mode n i t)=
      radius h mode n i (fun u=>CorrectedEnergyStatic.center (tags h mode n i u)) t:=by
  rw [BootstrapPatchQuantity.supportRadius,radius,disk_image h h3 mode n i ht]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨⟨y,hy⟩,mem_univ _,rfl⟩
  · rintro ⟨y,_,rfl⟩
    exact ⟨_,⟨y,y.property,rfl⟩,rfl⟩

/-- No support conclusion is assumed: the support term of the true
four-term quantity and the strict scalar margin imply the OPEN core. -/
theorem support_of_quantity {q L t A ξ:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (ht:t∈Icc (0:ℝ) 1)
    (hQ:BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t)≤A)
    (hSmall:A*SupportScale.polynomialRadius (eta q L n) (t/tau q L n)<ξ):
    SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
      Metric.ball (CorrectedEnergyStatic.center (tags h mode n i t)) (ξ*d q L n):=by
  have hd:=d_pos q L n
  have hAge:0≤t/tau q L n:=div_nonneg ht.1 (tau_pos q L n).le
  have hPoly:0<SupportScale.polynomialRadius (eta q L n) (t/tau q L n):=by
    unfold SupportScale.polynomialRadius
    exact mul_pos (Real.rpow_pos_of_pos (eta_pos q L n) _) (Real.rpow_pos_of_pos (by linarith only [hAge]) _)
  have hRad:BootstrapPatchQuantity.supportRadius (tags h mode n i t)/
      (d q L n*SupportScale.polynomialRadius (eta q L n) (t/tau q L n))≤A:=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hr:BootstrapPatchQuantity.supportRadius (tags h mode n i t)≤
      A*(d q L n*SupportScale.polynomialRadius (eta q L n) (t/tau q L n)):=
    (div_le_iff₀ (mul_pos hd hPoly)).mp hRad
  apply (support_ball_iff h h3 mode n i _ ht).mpr
  rw [←radius_eq h h3 mode n i ht]
  calc
    _ ≤ A*(d q L n*SupportScale.polynomialRadius (eta q L n) (t/tau q L n)):=hr
    _ = d q L n*(A*SupportScale.polynomialRadius (eta q L n) (t/tau q L n)):=by ring
    _ < d q L n*ξ:=mul_lt_mul_of_pos_left hSmall hd
    _ = ξ*d q L n:=mul_comm ..

/-- ONE large-scale condition before ALL finite cutoffs makes a fixed
actual patch bound imply any fixed strict receiving core, at every time
in the original physical unit interval, including zero and one. -/
theorem eventually_all {q A ξ:ℝ} (h3:3≤q) (hA:0≤A) (hξ:0<ξ):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} (h:Pair q L N hq)
      (mode:Fin 2) (n:ℕ) (i:Fin 4) (t:ℝ),t∈Icc (0:ℝ) 1→
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
        (tags h mode n i t)≤A→
      SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
        Metric.ball (CorrectedEnergyStatic.center (tags h mode n i t)) (ξ*d q L n):=by
  obtain ⟨η0,hη0,_,hSmall⟩:=SupportScale.exists_threshold hA hξ
  filter_upwards [SourceEtaSmall.eventually_all_small h3 hη0] with L hη
  intro N hq h mode n i t ht hQ
  apply support_of_quantity h h3 mode n i ht hQ
  apply hSmall _ (eta_pos q L n) (hη.2 n).2.1 _ (div_nonneg ht.1 (tau_pos q L n).le)
  exact (div_le_div_of_nonneg_right ht.2 (tau_pos q L n).le).trans
    (inv_tau_le_eta_neg_half h3 hη.1.le n)

end EulerLean.Patch.BootstrapPhysicalCoreMargin
