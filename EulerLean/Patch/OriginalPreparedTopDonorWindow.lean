import EulerLean.Patch.OriginalDonorScaleChoice
import EulerLean.Patch.OriginalTopLowerMonitors

/-! The top donor on the already chosen section and original source.
The first receiver supplies only its current and lower weak monitors. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalPreparedTopDonorWindow
open Set Euler Vortex Scales OriginalDonorScaleChoice
open QuietHierarchyEulerParameterFamily (Parameters)
open OriginalMaterialDonorQuery MaterialGeometricFirstExit

/-- The pair constants and one eventual scale work for every cutoff
and every angle of the same original finite family. The upper donor
history on each tested window is a conclusion of the physical estimates. -/
theorem exists_later {q B rn ap δ K a₀ C₀ : ℝ} (h : Admissible q rn ap δ)
    (hK : minimum B h≤K) (ha : a₀<0) (u : ℝ → VortexState)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃ Rp>0,Rp<3*rn/4 ∧ Rp≤ap/64 ∧ ∃ Cp≥(1:ℝ),∃ Cg≥(1:ℝ),
    ∀ Lrequest : ℝ,∃ L₀≥Lrequest,∀ L≥L₀,
      (∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
      ∀ {N : ℕ} {hq₀ : 1<q} (p : Parameters q L B N)
        {eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT → ∀ (ψ T : ℝ),0<T → T≤1 →
      ∀ (k : Fin (N+1)),(k:ℕ)+1=N → ∀ CQ Cgeo Ctail : ℝ,
      let Ω := (eT ψ).vorticity
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
      let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      (∀ t ∈ Icc (0:ℝ) T,region q L δ rn CQ k Ω μ μ₀ Weak t) →
      DonorWindow q L δ rn ap K Rp Cp Cg Cgeo Ctail 0 0 0 0 ψ T N k Ω μ μ₀ u := by
  obtain ⟨Rp,hRp,hRrn,hRap,Cp,hCp,Cg,hCg,hGiven⟩ := top_at B h hK
  refine ⟨Rp,hRp,hRrn,hRap,Cp,hCp,Cg,hCg,?_⟩
  intro Lrequest
  obtain ⟨Lt,hLt,hLater⟩ := hGiven a₀ ha u C₀ hSource Lrequest
  obtain ⟨L₀,h₀,_,hInit⟩ := TriggeredInitialCarrierParameters.exists_threshold h.exponent h.macro_pos (u 0) Lt
  refine ⟨L₀,hLt.trans h₀,?_⟩
  intro L hL hWidth N hq₀ p eT hTag ψ T hT hT₁ k hk CQ Cgeo Ctail
  dsimp only
  intro hW
  obtain ⟨hL8,hTest⟩ := hLater L (h₀.trans hL)
  have hLifted := OriginalTopLowerMonitors.from_given_top (Rpair:=Rp) (Cpair:=Cp) (Cstar:=Cg) (K:=K)
    h.exponent (L_pos_of_log_eight_le hL8).le h.macro_pos hRap hWidth u (hInit L hL)
    hT hT₁ p hTag ψ (fun H hp hHT => hTest p hTag ψ H hp (hHT.trans hT₁))
  have hWeak (t : ℝ) (ht : t∈Icc (0:ℝ) T) (j : ℕ) (hj : j<N) :=
    hW t ht ⟨j,by omega⟩
  have result := hLifted (fun t ht j hj => (hWeak t ht j hj).2.1)
    (fun t ht j hj => ⟨(hWeak t ht j hj).2.2.2,(hWeak t ht j hj).1⟩)
  exact result.2 k hk.symm Cgeo Ctail

end EulerLean.Patch.OriginalPreparedTopDonorWindow
