import EulerLean.Patch.SignedHierarchyData

/-! A single initial norm bound for every finite signed disk family
at one fixed hierarchy scale, allowing every disk center to vary
with the cutoff. The bound comes from the two summable disk norms. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFiniteDiskNorms
open Set MeasureTheory Euler Vortex Scales
open scoped ENNReal Topology

theorem mem_finite (q L:ℝ) (N:ℕ) (c:ℕ→Fin 4→Plane) (p:ℝ≥0∞) :
    MemLp (SignedHierarchyData.finiteDatum q L N c) p volume :=by
  exact memLp_finsetSum Finset.univ (fun (i:Fin 4) _=>
    (TranslatedDiskLp.memLp_finiteDensity (Finset.range N) (a q L) (Gamma q L) (fun n=>c n i) p).const_mul
      (ConfigurationField.strength i))

private theorem from_series {q L:ℝ} {p:ℝ≥0∞} [Fact (1≤p)]
    (hs:Summable (fun n=>‖Gamma q L n • TranslatedDiskLp.diskClass (a q L n) p 0‖)) :
    ∃B≥(0:ℝ),∀N:ℕ,∀c:ℕ→Fin 4→Plane,(eLpNorm (SignedHierarchyData.finiteDatum q L N c) p volume).toReal≤B :=by
  let u:=fun n=>‖Gamma q L n • TranslatedDiskLp.diskClass (a q L n) p 0‖
  let M:=∑' n,u n
  have hM:0≤M:=tsum_nonneg (fun _=>norm_nonneg _)
  refine ⟨4*M,mul_nonneg (by norm_num) hM,?_⟩
  intro N c
  let f:=fun i:Fin 4=>TranslatedDiskLp.finiteDensity (Finset.range N) (a q L) (Gamma q L) (fun n=>c n i)
  have hf (i:Fin 4):MemLp (f i) p volume:=TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hb (i:Fin 4):‖(hf i).toLp (f i)‖≤M:=by
    rw [show (hf i).toLp (f i)=∑ n∈Finset.range N,Gamma q L n • TranslatedDiskLp.diskClass (a q L n) p (c n i) from
      InfiniteDiskLp.finite_class _ _]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=u) (fun n _=>?_)).trans (hs.sum_le_tsum _ (fun _ _=>norm_nonneg _)))
    simp only [u,norm_smul,TranslatedDiskLp.norm_diskClass]
    exact le_rfl
  have hEq:(mem_finite q L N c p).toLp (SignedHierarchyData.finiteDatum q L N c)=
      ∑ i:Fin 4,ConfigurationField.strength i • (hf i).toLp (f i):=SignedHierarchyData.toLp_sum hf
  rw [←Lp.norm_toLp _ (mem_finite q L N c p),hEq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ _i:Fin 4,M:=Finset.sum_le_sum (fun i _=>by
      have he:‖ConfigurationField.strength i‖=1:=by fin_cases i <;> norm_num [ConfigurationField.strength]
      simpa only [norm_smul,he,one_mul] using hb i)
    _=4*M:=by simp [Finset.sum_const,nsmul_eq_mul]

theorem uniform {q L:ℝ} (hq:3≤q) (hL:0<L) :
    ∃M>0,∀N:ℕ,∀c:ℕ→Fin 4→Plane,
      (eLpNorm (SignedHierarchyData.finiteDatum q L N c) 1 volume).toReal+
        (eLpNorm (SignedHierarchyData.finiteDatum q L N c) (ENNReal.ofReal q) volume).toReal≤M ∧
      eLpNorm (SignedHierarchyData.finiteDatum q L N c) 1 volume+
        eLpNorm (SignedHierarchyData.finiteDatum q L N c) (ENNReal.ofReal q) volume≤ENNReal.ofReal M :=by
  let : Fact (1≤(1:ℝ≥0∞)):=⟨le_rfl⟩
  let : Fact (1≤ENNReal.ofReal q):=⟨one_le_ofReal_of_one_lt ((by norm_num : (1:ℝ)<3).trans_le hq)⟩
  obtain ⟨M₁,h₁,hOne⟩:=from_series (HierarchyDiskLp.summable_hierarchy_norm_one hq hL (fun _=>0))
  obtain ⟨Mq,hq₀,hQ⟩:=from_series (HierarchyDiskLp.summable_hierarchy_norm hq hL (fun _=>0))
  refine ⟨M₁+Mq+1,by linarith only [h₁,hq₀],?_⟩
  intro N c
  have hB:=(add_le_add (hOne N c) (hQ N c)).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
  refine ⟨hB,?_⟩
  have hfinite:=ENNReal.add_ne_top.mpr ⟨(mem_finite q L N c 1).eLpNorm_ne_top,(mem_finite q L N c (ENNReal.ofReal q)).eLpNorm_ne_top⟩
  rw [←ENNReal.ofReal_toReal hfinite,ENNReal.toReal_add (mem_finite q L N c 1).eLpNorm_ne_top
    (mem_finite q L N c (ENNReal.ofReal q)).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hB

theorem support {q L B:ℝ} (hq:3≤q) (hL:0≤L) (N:ℕ) (c:ℕ→Fin 4→Plane)
    (hc:∀n i,‖c n i‖≤B) :
    tsupport (SignedHierarchyData.finiteDatum q L N c) ⊆ Metric.closedBall (0:Plane) (B+etaStar q L) :=by
  have ha (n:ℕ):a q L n≤etaStar q L:=by
    rw [a_eq_etaStar_mul_rpow]
    apply mul_le_of_le_one_right (etaStar_pos q L).le
    exact Real.rpow_le_one (d_pos q L n).le (d_le_one hq hL n) (by linarith [E_pos hq])
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hout
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  rw [FiniteDiskBounds.zero_outside (Finset.range N) (a q L) (Gamma q L) (fun n=>c n i)
    (fun n _=>hc n i) (fun n _=>ha n) x hout,mul_zero]

end EulerLean.Patch.OriginalFiniteDiskNorms
