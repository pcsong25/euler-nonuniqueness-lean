import EulerLean.Patch.TranslatedDiskLp
import EulerLean.Scales.Hierarchy

/-!
# Summable actual L1/Lq norms of the fixed hierarchy of disks

Source PDF21, (3.1)–(3.3), and the common datum in Section6.3. The
original normalized OPEN-disk density has its already proved finite norm.
Actual measure-preserving translation and the exact scale identities give
its literal weighted Lq class norm, with decay d_n^(kappa/q). Both L1 and
Lq norm series are therefore genuinely summable for ONE fixed L>0,
independently of ALL centers. No disjointness, cutoff-dependent scale,
assigned norm, tail or initial-limit certificate is assumed. The stronger
triangle-norm summability will construct one common raw infinite datum;
that datum, its compact carrier and the finite instability remain separate.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyDiskLp
open Set Filter MeasureTheory Scales TranslatedDiskLp
open scoped ENNReal Topology

theorem norm_disk {η p:ℝ} (hη:0<η) (hp:1≤p) (c:Plane):
    ‖diskClass η (ENNReal.ofReal p) c‖=
      Real.pi^(1/p-1)*η^(2/p-2):=by
  have : Fact (1≤ENNReal.ofReal p):=⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  rw [norm_diskClass,Lp.norm_toLp]
  rw [DiskDensity.eLpNorm_density_toReal hη (by positivity),ENNReal.toReal_ofReal (by linarith : 0≤p)]
  have hb:0<Real.pi*η^2:=by positivity
  rw [←Real.rpow_neg_one,←Real.rpow_add hb]
  rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg η),←Real.rpow_natCast_mul hη.le]
  congr 1 <;> congr 1 <;> norm_num <;> ring

theorem norm_hierarchy {q L:ℝ} (hq:3≤q) (n:ℕ) (c:Plane):
    ‖Gamma q L n • diskClass (a q L n) (ENNReal.ofReal q) c‖=
      Real.pi^(1/q-1)*etaStar q L^(2/q-2)*d q L n^(kappa q/q):=by
  have hq0:0<q:=by linarith
  have : Fact (1≤ENNReal.ofReal q):=⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)≤q)⟩
  rw [norm_smul,Real.norm_of_nonneg (Gamma_pos q L n).le,norm_disk (a_pos q L n) (by linarith) c]
  rw [Gamma,a_eq_etaStar_mul_rpow,Real.mul_rpow (etaStar_pos q L).le (Real.rpow_pos_of_pos (d_pos q L n) _).le,
    ←Real.rpow_mul (d_pos q L n).le]
  calc
    _=Real.pi^(1/q-1)*etaStar q L^(2/q-2)*(d q L n^beta q*d q L n^((1+E q)*(2/q-2))):=by ring
    _=_:=by
      rw [←Real.rpow_add (d_pos q L n)]
      congr 2
      unfold kappa
      field_simp
      ring

theorem summable_hierarchy_norm {q L:ℝ} (hq:3≤q) (hL:0<L) (c:ℕ→Plane):
    Summable (fun n=>‖Gamma q L n • diskClass (a q L n) (ENNReal.ofReal q) (c n)‖):=by
  have hr:0<kappa q/q:=div_pos (kappa_pos hq) (by linarith)
  simp_rw [norm_hierarchy hq]
  exact (summable_d_rpow hq hL hr).mul_left _

theorem norm_hierarchy_one (q L:ℝ) (n:ℕ) (c:Plane):
    ‖Gamma q L n • diskClass (a q L n) 1 c‖=Gamma q L n:=by
  rw [norm_smul,Real.norm_of_nonneg (Gamma_pos q L n).le,norm_diskClass,Lp.norm_toLp,
    DiskDensity.eLpNorm_density_toReal (a_pos q L n) (by norm_num : (1:ℝ≥0∞)≠0)]
  norm_num
  field_simp [Real.pi_ne_zero,(a_pos q L n).ne']

theorem summable_hierarchy_norm_one {q L:ℝ} (hq:3≤q) (hL:0<L) (c:ℕ→Plane):
    Summable (fun n=>‖Gamma q L n • diskClass (a q L n) 1 (c n)‖):=by
  simp_rw [norm_hierarchy_one]
  exact summable_Gamma hq hL

end EulerLean.Patch.HierarchyDiskLp
