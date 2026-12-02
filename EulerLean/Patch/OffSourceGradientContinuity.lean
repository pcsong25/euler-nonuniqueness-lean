import EulerLean.Patch.OffSourceVelocityContinuity

/-!
# Parameter continuity of the ORIGINAL off-source canonical gradient

Actual strong L1 classes, a continuous receiver and ONE compact active
pair tube give genuine original mu*DK row integrability, the true
canonical spatial derivative identity, and continuity of that ACTUAL
operator. A cutoff of DK is used only to apply the strong-L1 compact
pairing theorem; equality on active pairs identifies the original rows.
No time derivative, assigned gradient, Top bound or endpoint time jet is
supplied. Arbitrary topological parameters may include CLOSED time.
Source PDF pp.30--32, the closed spatial regularity prerequisite.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceGradientContinuity
open Set Filter MeasureTheory Euler
open scoped Topology
variable {A : Type*} [TopologicalSpace A]

theorem continuous_gradient {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    (μ : A → Plane → ℝ) (hμ : ∀ a, MemLp (μ a) 1 volume)
    (hμc : Continuous (fun a => (hμ a).toLp (μ a)))
    (x : A → Plane) (hx : Continuous x)
    (hTube : ∀ a, ∀ᵐ y ∂(volume : Measure Plane), μ a y ≠ 0 → (x a,y) ∈ K) :
    (∀ a, Integrable (fun y : Plane => μ a y • fderiv ℝ kernel (x a-y)) volume ∧
      fderiv ℝ (canonicalVelocity (μ a)) (x a)=
        ∫ y : Plane, μ a y • fderiv ℝ kernel (x a-y)) ∧
      Continuous (fun a => fderiv ℝ (canonicalVelocity (μ a)) (x a)) := by
  obtain ⟨H,hH,hEq⟩ := OffSourceVelocityContinuity.exists_cutoff_gradient hK hgap
  let D : Set Plane := Prod.snd '' K
  have hD : IsCompact D := hK.image continuous_snd
  have hs (a : A) : ∀ᵐ y ∂(volume : Measure Plane), y ∉ D → μ a y=0 := by
    filter_upwards [hTube a] with y hy hn
    by_contra hz
    exact hn ⟨(x a,y),hy hz,rfl⟩
  have hc : Continuous (fun p : A × Plane => H (x p.1,p.2)) :=
    hH.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  have hh := MovingL1CarrierIntegral.continuous_weighted hD μ hμ hμc hs
    (fun a y => H (x a,y)) hc
  have he (a : A) : (fun y : Plane => μ a y • H (x a,y)) =ᵐ[volume]
      (fun y : Plane => μ a y • fderiv ℝ kernel (x a-y)) := by
    filter_upwards [hTube a] with y hy
    by_cases hz : μ a y=0
    · rw [hz]
      exact (zero_smul ℝ (H (x a,y))).trans
        (zero_smul ℝ (fderiv ℝ kernel (x a-y))).symm
    · rw [hEq _ (hy hz),KernelGradient.fderiv_kernel (hgap (hy hz))]
  obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  have hActual (a : A) : fderiv ℝ (canonicalVelocity (μ a)) (x a)=
      ∫ y : Plane, μ a y • fderiv ℝ kernel (x a-y) := by
    have ht := OffSourceKernelIntegral.fderiv_eq_integral (memLp_one_iff_integrable.mp (hμ a))
      aemeasurable_id hd ((hTube a).mono (fun y hy hn => hKd (x a,y) (hy hn)))
    simpa only [id_eq,canonicalVelocity] using! ht.2
  refine ⟨fun a => ⟨(hh.1 a).congr (he a),hActual a⟩,?_⟩
  apply hh.2.congr
  intro a
  exact (integral_congr_ae (he a)).trans (hActual a).symm
end EulerLean.Patch.OffSourceGradientContinuity
