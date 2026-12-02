import EulerLean.Patch.DiskDensity
import EulerLean.Euler.Compactness
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Genuine Lp continuity of the literal finite signed disk data

Source PDF67–68, initial-data continuity in Corollary6.6; also the
finite-tag ingredient for the common datum in Section6.3. Each actual disk
is the original normalized open-disk density translated by its center.
Primary continuous MP composition proves continuity of its ACTUAL Lp
class for every finite p>=1. Its norm is translation invariant.

Finite sums use the literal signed strengths and radii. Actual Lp
membership precedes quotient algebra; explicit representative congruence
and proved toLp add/smul identities show that the continuous sum is the
class of the ORIGINAL raw finite density. Thus center convergence gives
genuine InitialLpConvergence, including simultaneously p=1 and p=q.
No center-to-data continuity, disjointness, common tail estimate or
solution/flow/section-crossing continuity is assumed or concluded.
The full Corollary6.6 and infinite common datum remain open.
-/

noncomputable section
namespace EulerLean.Patch.TranslatedDiskLp
open Set Filter MeasureTheory
open scoped ENNReal Topology

def density (η:ℝ) (c:Plane) (x:Plane):ℝ:=DiskDensity.density η (x+ -c)

theorem memLp (η:ℝ) (c:Plane) (p:ℝ≥0∞):MemLp (density η c) p volume:=
  (DiskDensity.memLp_density η p).comp_measurePreserving (measurePreserving_add_right volume (-c))

def shift (c:Plane):C(Plane,Plane):=⟨fun x=>x+ -c,continuous_id.add continuous_const⟩

theorem continuous_shift:Continuous shift:=by
  exact (⟨fun p:Plane×Plane=>p.2+ -p.1,by fun_prop⟩:C(Plane×Plane,Plane)).curry.continuous

def diskClass (η:ℝ) (p:ℝ≥0∞) (c:Plane):Lp ℝ p (volume:Measure Plane):=
  (memLp η c p).toLp (density η c)

theorem continuous_class (η:ℝ) {p:ℝ≥0∞} (hp:1≤p) (hpfin:p≠⊤):by
  let :Fact (1≤p):=⟨hp⟩
  exact Continuous (diskClass η p) :=by
  have : Fact (1≤p):=⟨hp⟩
  have hc:Continuous (fun c:Plane=> Lp.compMeasurePreserving (shift c)
      (measurePreserving_add_right volume (-c)) ((DiskDensity.memLp_density η p).toLp (DiskDensity.density η))):=
    continuous_const.compMeasurePreservingLp continuous_shift _ hpfin
  exact hc

theorem norm_diskClass (η:ℝ) (p:ℝ≥0∞) [Fact (1≤p)] (c:Plane):
    ‖diskClass η p c‖=‖(DiskDensity.memLp_density η p).toLp (DiskDensity.density η)‖:=
  by
    change ‖Lp.compMeasurePreserving (fun x:Plane => x+ -c)
      (measurePreserving_add_right volume (-c))
      ((DiskDensity.memLp_density η p).toLp (DiskDensity.density η))‖=_
    exact Lp.norm_compMeasurePreserving _ _

def finiteDensity {J:Type*} (s:Finset J) (η Γ:J→ℝ) (c:J→Plane) (x:Plane):ℝ:=
  ∑j∈s,Γ j*density (η j) (c j) x

theorem memLp_finiteDensity {J:Type*} (s:Finset J) (η Γ:J→ℝ) (c:J→Plane) (p:ℝ≥0∞):
    MemLp (finiteDensity s η Γ c) p volume:=by
  exact memLp_finsetSum s (fun j _ => (memLp (η j) (c j) p).const_smul (Γ j))

theorem continuous_finiteDensity_class {J:Type*} (s:Finset J) (η Γ:J→ℝ)
    {p:ℝ≥0∞} (hp:1≤p) (hpfin:p≠⊤):
    by
      let :Fact (1≤p):=⟨hp⟩
      exact Continuous (fun c:J→Plane => (memLp_finiteDensity s η Γ c p).toLp (finiteDensity s η Γ c)):=by
  classical
  have : Fact (1≤p):=⟨hp⟩
  have he (c:J→Plane): (memLp_finiteDensity s η Γ c p).toLp (finiteDensity s η Γ c)=
      ∑j∈s,Γ j • diskClass (η j) p (c j) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (MemLp.toLp_congr (memLp_finiteDensity ∅ η Γ c p) MemLp.zero
          (Eventually.of_forall (fun x => by simp only [finiteDensity,Finset.sum_empty,Pi.zero_apply]))).trans
          (MemLp.toLp_zero MemLp.zero)
    | @insert j s hj ih =>
      have heq : finiteDensity (insert j s) η Γ c =
          (Γ j • density (η j) (c j))+finiteDensity s η Γ c := by
        funext x
        simp only [finiteDensity,Finset.sum_insert hj,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have hmj := (memLp (η j) (c j) p).const_smul (Γ j)
      calc
        _ = (hmj.add (memLp_finiteDensity s η Γ c p)).toLp
            ((Γ j • density (η j) (c j))+finiteDensity s η Γ c) :=
          MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun heq))
        _ = hmj.toLp (Γ j • density (η j) (c j))+
            (memLp_finiteDensity s η Γ c p).toLp (finiteDensity s η Γ c) := MemLp.toLp_add _ _
        _ = _ := by rw [MemLp.toLp_const_smul,ih,Finset.sum_insert hj]; rfl
  simp_rw [he]
  exact continuous_finsetSum s (fun j _ => ((continuous_class (η j) hp hpfin).comp (continuous_apply j)).const_smul (Γ j))

theorem initial_convergence {J:Type*} (s:Finset J) (η Γ:J→ℝ)
    {p:ℝ≥0∞} (hp:1≤p) (hpfin:p≠⊤) {cn:ℕ→J→Plane} {c:J→Plane}
    (hc:Tendsto cn atTop (𝓝 c)) :
    Compactness.InitialLpConvergence (fun n => finiteDensity s η Γ (cn n))
      (finiteDensity s η Γ c) p hp := by
  have : Fact (1≤p):=⟨hp⟩
  exact ⟨fun n => memLp_finiteDensity s η Γ (cn n) p,memLp_finiteDensity s η Γ c p,
    ((continuous_finiteDensity_class s η Γ hp hpfin).tendsto c).comp hc⟩

end EulerLean.Patch.TranslatedDiskLp
