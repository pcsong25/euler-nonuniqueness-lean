import EulerLean.Patch.BootstrapSectionRestriction

/-! The actual first-stop horizon is the supremum of genuine closed
regimes on the SAME original finite pair. No closedness of open physical
carriers, phase-limit existence or attained maximal regime is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFirstStopHorizon
open Set Euler Vortex BootstrapFinitePair Definition41 BootstrapSectionRestriction
variable {q L:ℝ} {N:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

/-- Every strictly earlier prefix is a real regime and every strictly
later unit prefix fails. Membership AT the supremum is left for the
actual strict endpoint arguments. This includes a possible zero stop. -/
theorem exists_boundary (initial:Regime C B r h 0):
    ∃S∈Icc (0:ℝ) 1,(∀T∈Ico (0:ℝ) S,Regime C B r h T) ∧
      ∀T∈Ioc S (1:ℝ),¬Regime C B r h T:=by
  let E:Set ℝ:={T | T∈Icc (0:ℝ) 1 ∧ Regime C B r h T}
  have zero:(0:ℝ)∈E:=⟨⟨le_rfl,zero_le_one⟩,initial⟩
  have nonempty:E.Nonempty:=⟨0,zero⟩
  have bounded:BddAbove E:=⟨1,fun _ ht=>ht.1.2⟩
  let S:=sSup E
  have hS:S∈Icc (0:ℝ) 1:=⟨le_csSup bounded zero,csSup_le nonempty (fun _ ht=>ht.1.2)⟩
  refine ⟨S,hS,?_,?_⟩
  · intro T ht
    obtain ⟨U,hU,hTU⟩:=exists_lt_of_lt_csSup nonempty ht.2
    exact regime_prefix ht.1 hTU.le hU.2
  · intro T ht reg
    have hTE:T∈E:=⟨⟨hS.1.trans ht.1.le,ht.2⟩,reg⟩
    exact ht.1.not_ge (le_csSup bounded hTE)

/-- A genuinely constructed positive seed forces a positive stop.
There is no extra positive-time assumption about all original parameters;
for a shooting-box boundary the preceding theorem still allows S=0. -/
theorem exists_positive_boundary (seed:∃T∈Ioc (0:ℝ) 1,Regime C B r h T):
    ∃S∈Ioc (0:ℝ) 1,(∀T∈Ico (0:ℝ) S,Regime C B r h T) ∧
      ∀T∈Ioc S (1:ℝ),¬Regime C B r h T:=by
  obtain ⟨T,hT,reg⟩:=seed
  obtain ⟨S,hS,before,after⟩:=exists_boundary (regime_prefix le_rfl hT.1.le reg)
  have hTS:T≤S:=by
    by_contra hn
    exact after T ⟨lt_of_not_ge hn,hT.2⟩ reg
  exact ⟨S,⟨hT.1.trans_le hTS,hS.2⟩,before,after⟩

end EulerLean.Patch.BootstrapFirstStopHorizon
