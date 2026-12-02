import EulerLean.Patch.SourceCanonicalCompanionSharp
import EulerLean.Patch.BootstrapArcMaterialScaling

/-! The normalized pair lengths, separation, variance and open component
cores in Lemma 5.3 on each stopped outgoing interval (printed p. 41). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingPairGeometry
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry BootstrapSectionTimes Definition41 SourceNormalizationJetsC1
open scoped ENNReal

variable {q L H : ℝ} {N n : ℕ} {hq : 1<q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem entry_mem (hg : Regime C B r h H) (hn : n≤N) {tin : ℝ}
    (hout : outgoing q L N n H C.hStar C.Rout (tags h)=some tin) : tin∈Icc (0:ℝ) H :=
  (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout)
    hg.2.2.choose_spec.2.1.1.1 (tags h) (N-n)).2 tin (by simpa only [outgoing,if_pos hn] using hout)

private theorem dilated_lengths (b:Configuration) {d:ℝ} (hd:0<d) :
    let z:=fun i=>d⁻¹ • b i
    ‖GeneralPairs.d₁ z‖=‖GeneralPairs.d₁ b‖/d ∧
    ‖GeneralPairs.d₂ z‖=‖GeneralPairs.d₂ b‖/d ∧
    ‖GeneralPairs.q z‖=‖GeneralPairs.q b‖/d := by
  have hn (x:Plane) : ‖d⁻¹ • x‖=‖x‖/d:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,div_eq_inv_mul]
  have hqv : GeneralPairs.q (fun i=>d⁻¹ • b i)=d⁻¹ • GeneralPairs.q b:=by
    simp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂,Complex.real_smul]
    ring
  exact ⟨by simpa only [GeneralPairs.d₁,smul_sub] using hn (b 0-b 2),
    by simpa only [GeneralPairs.d₂,smul_sub] using hn (b 1-b 3),by rw [hqv,hn]⟩

/-- Each queried time is in the original closed pair stage. The clock
starts at its actual outgoing option and all four variances are those
of the same transported and dilated physical probabilities. -/
theorem at_time (hg : Regime C B r h H) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hK:16≤C.Kout) (hn:n≤N) {tin s:ℝ}
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin) (hs:0≤s)
    (hend:tin+tau q L n*s≤H) :
    let dₙ:=d q L n
    let τ:=tau q L n
    let t:=time tin τ s
    let μ:=canonicalTags h 1 n
    let ν:=SourceNormalizationExteriorC1.components tin τ dₙ μ
    let y:=fun i=>TransportMoment.centroid (ν i) s
    let a:=pairRadius h n tin
    let D:=min C.c₀ (1/2)*(C.Kout+s)
    (0<a ∧ a≤(1/2:ℝ)/8 ∧ 4≤D ∧ D≤(C.Kout+s)/2) ∧
      ((1/2:ℝ)≤‖GeneralPairs.d₁ y‖ ∧ ‖GeneralPairs.d₁ y‖≤2) ∧
      ((1/2:ℝ)≤‖GeneralPairs.d₂ y‖ ∧ ‖GeneralPairs.d₂ y‖≤2) ∧ D≤‖GeneralPairs.q y‖ ∧
      (∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (TransportMoment.centroid (μ i) t) (dₙ*a)→μ i t x=0) ∧
      (∑i:Fin 4,variance (ν i s))≤(8*C.Cpair)*(eta q L n)^2 := by
  let dₙ:=d q L n
  let τ:=tau q L n
  let t:=time tin τ s
  let b:=BootstrapFinitePair.centers h 1 n t
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tin τ dₙ μ
  have hd:=d_pos q L n
  have hτ:=tau_pos q L n
  have htin:=entry_mem hg hn hout
  have hafter : tin≤t:=le_add_of_nonneg_right (mul_nonneg hτ.le hs)
  have ht:t∈Icc (0:ℝ) H:=⟨htin.1.trans hafter,hend⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have gg:=SourceCanonicalCompanionSharp.pair_geometry hg hArc hcone hn ht hafter hout
  have hp (i:Fin 4):=BootstrapArcMaterial.probability_at hg 1 ht n i
  have hb (i:Fin 4):TransportMoment.centroid (μ i) t=b i:=
    integral_congr_ae ((hp i).2.2.2.mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hsc (i:Fin 4):=BootstrapArcMaterial.scaling hg 1 ht hn i
  have hz:(fun i=>TransportMoment.centroid (ν i) s)=fun i=>dₙ⁻¹ • b i:=by
    funext i
    exact (hsc i).2.1.trans (congrArg (dₙ⁻¹ • ·) (hb i))
  have hh:=dilated_lengths b hd
  have hphys : (Gamma q L n/dₙ)*(t-tin)=dₙ*s:=by
    dsimp only [t,time,τ,tau,dₙ]
    field_simp [(Gamma_pos q L n).ne',hd.ne']
    ring
  have hConeN : C.c₀*((C.Kout+s)*dₙ)≤‖GeneralPairs.q b‖:=by
    have he:=gg.cone
    change C.c₀*(C.Kout*dₙ+(Gamma q L n/dₙ)*(t-tin))≤_ at he
    rw [hphys] at he
    simpa only [add_mul,mul_comm s] using he
  have hc0:0<C.c₀:=hg.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnK:0≤C.Kout+s:=by linarith only [hK,hs]
  have hmin : 4≤min C.c₀ (1/2)*(C.Kout+s):=by
    rcases le_total C.c₀ (1/2) with hl|hl
    · rw [min_eq_left hl,mul_add]
      linarith only [hcone,mul_nonneg hc0.le hs]
    · rw [min_eq_right hl]
      linarith only [hK,hs]
  have hD:=mul_le_mul_of_nonneg_right (min_le_left C.c₀ (1/2)) hnK
  have hUpper:=mul_le_mul_of_nonneg_right (min_le_right C.c₀ (1/2)) hnK
  dsimp only
  rw [hz,hh.1,hh.2.1,hh.2.2]
  refine ⟨⟨gg.radius_pos,by linarith only [gg.radius_le],hmin,by linarith only [hUpper]⟩,
    ⟨(le_div_iff₀ hd).mpr (by linarith only [gg.first.1,hd]),(div_le_iff₀ hd).mpr gg.first.2⟩,
    ⟨(le_div_iff₀ hd).mpr (by linarith only [gg.second.1,hd]),(div_le_iff₀ hd).mpr gg.second.2⟩,
    ?_,?_,?_⟩
  · exact hD.trans ((le_div_iff₀ hd).mpr (by simpa only [mul_assoc] using hConeN))
  · intro i
    rw [hb i,mul_comm (d q L n)]
    exact vanishes_off hg.1 1 n i ht1 (gg.core i)
  · have hstage:inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=⟨rfl,tin,hafter,hout⟩
    have hsum (i:Fin 4):variance (ν i s)≤(2*C.Cpair)*(eta q L n)^2:=by
      have hpq:=((hg.2.2.choose_spec.2.1.2.2 1 n hn t ht).2.2.1 .pair hstage i)
      rw [←quantity_congr (hp i).2.2.2 hd] at hpq
      have hpv:variance (μ i t)≤(2*C.Cpair)*(dₙ*eta q L n)^2:=
        (div_le_iff₀ (sq_pos_of_pos (mul_pos hd (eta_pos q L n)))).mp ((le_max_left _ _).trans hpq)
      calc
        variance (ν i s) = (dₙ⁻¹)^2*variance (μ i t):=(hsc i).2.2.2.2.2.1
        _ ≤ (dₙ⁻¹)^2*((2*C.Cpair)*(dₙ*eta q L n)^2):=mul_le_mul_of_nonneg_left hpv (sq_nonneg _)
        _ = (2*C.Cpair)*(eta q L n)^2:=by field_simp [(show dₙ≠0 from hd.ne')]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hsum i)).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring)

end EulerLean.Patch.BootstrapOutgoingPairGeometry
