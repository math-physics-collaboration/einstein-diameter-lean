import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3h

/-!
# Near-plane coframe, file i: the `θ̃`-row of the end coframe, jets at chart points only (copy of `aek_basicPull_read`, `aek_readU_theta`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models AHEndModel EndDefs PcbPlus ExtX4 Phi1RR2 ShellReduceAux EGM9

/-- `aek_basicPull_read` with hypotheses only at the chart points `affB_X1 v`, `v` in the unit ball (and smoothness on an
arbitrary open `U` containing them). -/
theorem n3_basicPull_read (j k : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3)
    (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ) (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (B : ℝ) (U : Set NX),
    GHPtG P AH north x₀ s hi →
    (∀ v ∈ ball (0 : E7) 1, ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v)) →
    IsOpen U → (∀ v ∈ ball (0 : E7) 1, affB_X1 P x₀ s v ∈ U) →
    ContDiffOn ℝ j (nxFramed P n₀ om) U →
    (∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) (affB_X1 P x₀ s v)‖ ≤ B) →
    EndReadU P n₀ north x₀ ψ₀ s (basicPull P om) j (Cj * B) := by
  refine ⟨j + 3, by positivity, ?_⟩
  intro P AH n₀ north x₀ ψ₀ s hi om B U hG hZ hUo hmapU hC hB
  have hs : 0 < s := hG.1
  set om' := nxFramed P n₀ om with hom'
  set cB : NX := ((0 : E3), P.gs • xtL_X1 x₀) with hcB
  have haff : ContDiff ℝ ∞ (affB_X1 P x₀ s) := by
    unfold affB_X1
    exact contDiff_const.add ((s • linB_X1 : E7 →L[ℝ] NX).contDiff)
  have hF : ContDiffOn ℝ j (fun v => om' (affB_X1 P x₀ s v)) (ball (0 : E7) 1) :=
    hC.comp (haff.of_le (by simp)).contDiffOn hmapU
  have hRc : ContDiffOn ℝ j (fun v => (Lc_X1 k) (om' (affB_X1 P x₀ s v))) (ball (0 : E7) 1) :=
    (Lc_X1 k).contDiff.comp_contDiffOn hF
  have hread : ∀ v ∈ ball (0 : E7) 1, ghReadW P n₀ north x₀ ψ₀ s (basicPull P om) v =
      (Lc_X1 k) (om' (affB_X1 P x₀ s v)) := fun v hv =>
    aek_read_eq P n₀ north x₀ ψ₀ s hs AH hi hG om hZ v hv
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _) 0 (by simp)
    simpa using (le_trans (by positivity) this)
  have hjets : ∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (fun v => (Lc_X1 k) (om' (affB_X1 P x₀ s v))) v‖ ≤ B := by
    intro i hi v hv
    have hFat : ContDiffAt ℝ j (fun v => om' (affB_X1 P x₀ s v)) v :=
      hF.contDiffAt (isOpen_ball.mem_nhds hv)
    have h1 := (Lc_X1 k).norm_iteratedFDeriv_comp_left hFat (by exact_mod_cast hi)
    set g' : E7 →L[ℝ] NX := s • linB_X1 with hg'
    set S : Set NX := {y | y + cB ∈ U} with hS
    have hSo : IsOpen S := hUo.preimage (continuous_id.add continuous_const)
    have hgo : IsOpen (g' ⁻¹' S) := hSo.preimage g'.continuous
    have hfS : ContDiffOn ℝ j (fun y => om' (y + cB)) S :=
      hC.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
    have hvS : g' v ∈ S := by
      show g' v + cB ∈ U
      have : g' v + cB = affB_X1 P x₀ s v := by simp [affB_X1, hg', hcB, add_comm]
      rw [this]; exact hmapU v hv
    have hFeq : (fun v => om' (affB_X1 P x₀ s v)) = (fun y => om' (y + cB)) ∘ g' := by
      funext v; simp [affB_X1, hg', hcB, add_comm]
    have key := g'.iteratedFDerivWithin_comp_right hfS hSo.uniqueDiffOn hgo.uniqueDiffOn hvS
      (by exact_mod_cast hi : i ≤ (j : ℕ∞ω))
    rw [iteratedFDerivWithin_of_isOpen _ hgo (show v ∈ g' ⁻¹' S from hvS),
      iteratedFDerivWithin_of_isOpen _ hSo hvS, iteratedFDeriv_comp_add_right, ← hFeq] at key
    have hpt : g' v + cB = affB_X1 P x₀ s v := by simp [affB_X1, hg', hcB, add_comm]
    rw [hpt] at key
    have hg's : ‖g'‖ ≤ s := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg hs.le]
      calc s * ‖linB_X1‖ ≤ s * 1 := by gcongr; exact norm_linB_le_X1
        _ = s := mul_one _
    have h2 : ‖iteratedFDeriv ℝ i (fun v => om' (affB_X1 P x₀ s v)) v‖ ≤
        ‖iteratedFDeriv ℝ i om' (affB_X1 P x₀ s v)‖ * s ^ i := by
      rw [key]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    have h3 := hB i hi v hv
    calc _ ≤ ‖Lc_X1 k‖ * ‖iteratedFDeriv ℝ i (fun v => om' (affB_X1 P x₀ s v)) v‖ := h1
      _ ≤ 1 * (‖iteratedFDeriv ℝ i om' (affB_X1 P x₀ s v)‖ * s ^ i) :=
          mul_le_mul (norm_Lc_le_X1 k) h2 (norm_nonneg _) zero_le_one
      _ ≤ B := by rw [one_mul, mul_comm]; exact h3
  refine ⟨hRc.congr hread, ?_⟩
  have hj : ∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s (basicPull P om)) v‖ ≤ B := by
    intro i hi v hv
    rw [iteratedFDeriv_congr_open_X1 _ isOpen_ball _ _ hread i v hv]
    exact hjets i hi v hv
  exact holder_of_jets_X1 hB0 hj

variable {Is : ℕ → ConstructionInput}

theorem n3_affB_fst_le (P : Params) (x₀ : E3) {s : ℝ} (hs : 0 < s) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ‖(affB_X1 P x₀ s v).1‖ ≤ s := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have : (affB_X1 P x₀ s v).1 = s • (linB_X1 v).1 := by simp [affB_X1]
  rw [this, norm_smul, Real.norm_of_nonneg hs.le]
  nlinarith [norm_linB_fst_le_X1 v, norm_nonneg (linB_X1 v).1]

theorem n3_affB_snd_norm (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {v : E7}
    (hZ : ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v)) :
    ‖(affB_X1 P x₀ s v).2‖ = P.gs * sqNorm (ghF P north x₀ ψ₀ s (wProj v)) := by
  have h := congrArg Prod.snd (endXmap_chart_X1 P n₀ north x₀ ψ₀ s v hZ)
  have h2 : (endXmap P (ghChartW P n₀ north x₀ ψ₀ s v)).2 = P.gs • Xt (ghF P north x₀ ψ₀ s (wProj v)) := rfl
  have h3 : (nxPt P n₀ (affB_X1 P x₀ s v)).2 = (affB_X1 P x₀ s v).2 := rfl
  rw [h2, h3] at h
  rw [← h, norm_smul, Xt_norm, Real.norm_eq_abs, abs_of_pos P.gs_pos]

set_option maxHeartbeats 800000 in
/-- `aek_readU_theta` for `GHPtG` at `hi = 2r_c`, with the smallness of `|X|` only at the chart points (tube). -/
theorem n3_readU_theta (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPtG (Is N).P (Is N).AH north x₀ s (2 * Scales.rc (Is N).P) →
      (∀ v ∈ ball (0 : E7) 1, ghChartW (Is N).P n₀ north x₀ ψ₀ s v ∈ tubeDom (Is N).P) →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 1) (aekThetaFo (Is N) Fm) 3 C := by
  obtain ⟨Cg, N₀, hCg0, hjets⟩ := GaugeExtX.gaugeA_jets hI hF
  obtain ⟨Cth, hCth0, hth⟩ := aek_readU_gsTheta
  obtain ⟨Cj, hCj0, hCj⟩ := n3_basicPull_read 3 1
  refine ⟨Cth + Cj * (Cg * (1 / 32)), N₀, by positivity, fun N hN Fm n₀ north x₀ ψ₀ s hG htube => ?_⟩
  have hs : 0 < s := hG.1
  have hhi : (Is N).P.gs * ‖x₀‖ ≤ 2 * Scales.rc (Is N).P := hG.2.2.2.1
  have hsx : s ≤ (Is N).P.gs * ‖x₀‖ := hG.2.2.1
  set I := Is N with hIdef
  have hLT := I.P.LT_pos
  have hg := I.P.gs_pos
  have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
  have hsLT : s ≤ I.P.LT := by rw [hrc] at hhi; linarith
  set om : NX → NX [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (I.N.A Fm q) with hom
  set B : ℝ := Cg * Scales.mt I.P * I.P.LT with hB
  have hmt0 : 0 ≤ Scales.mt I.P := by unfold Scales.mt; have := I.P.L2_pos; have := I.P.L3_pos; positivity
  have hB0 : 0 ≤ B := by positivity
  have hZ : ∀ v ∈ ball (0 : E7) 1, ghX0 (ghF I.P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ I.P s • ghX3 (wProj v) := fun v hv =>
    aek_ghX0_ghF I.P I.AH north x₀ ψ₀ s _ hG ((prc_wProj_norm_le v).trans_lt (by simpa using hv))
  have hAs : ContDiffOn ℝ ∞ om {p : NX | ‖p.2‖ < I.P.r1} := by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn (I.N.A_smooth Fm)
    exact h
  have hUo : IsOpen {p : NX | ‖p.2‖ < I.P.r1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hsnd : ∀ v ∈ ball (0 : E7) 1, ‖(affB_X1 I.P x₀ s v).2‖ < I.P.r1 := by
    intro v hv
    rw [n3_affB_snd_norm I.P n₀ north x₀ ψ₀ s (hZ v hv)]
    exact (htube v hv).2
  have hC : ContDiffOn ℝ 3 (nxFramed I.P n₀ om) {p : NX | ‖p.2‖ < I.P.r1} :=
    (ExtJet.contDiffOn_nxFramed_inf I.P n₀ om hAs).of_le (by simp)
  have hJ : ∀ i ≤ 3, ∀ v ∈ ball (0 : E7) 1,
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed I.P n₀ om) (affB_X1 I.P x₀ s v)‖ ≤ B := by
    intro i hi v hv
    have hj := hjets N hN Fm n₀ i (by omega) (affB_X1 I.P x₀ s v)
      ((n3_affB_fst_le I.P x₀ hs hv).trans hsLT) (hsnd v hv)
    have e : I.P.LT ^ (1 - (i : ℤ)) = I.P.LT * (I.P.LT ^ i)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hLT.ne', zpow_one, zpow_neg, zpow_natCast]
    rw [e] at hj
    have hpow : s ^ i ≤ I.P.LT ^ i := pow_le_pow_left₀ hs.le hsLT i
    have hLi : 0 < I.P.LT ^ i := pow_pos hLT i
    calc s ^ i * ‖iteratedFDeriv ℝ i (nxFramed I.P n₀ om) (affB_X1 I.P x₀ s v)‖
        ≤ I.P.LT ^ i * (Cg * Scales.mt I.P * (I.P.LT * (I.P.LT ^ i)⁻¹)) :=
          mul_le_mul hpow hj (norm_nonneg _) hLi.le
      _ = B := by rw [hB]; field_simp
  have h2 := hCj I.P I.AH n₀ north x₀ ψ₀ s _ om B {p : NX | ‖p.2‖ < I.P.r1} hG hZ hUo hsnd hC hJ
  have h1 := hth I.P I.AH n₀ north x₀ ψ₀ s _ hG
  have h3 := endReadU_add'_X1 I.P n₀ north x₀ ψ₀ s (fun w ↦ I.P.gs • endTheta w.2) (basicPull I.P om) 3 Cth (Cj * B)
    hCth0 (by positivity) h1 h2
  refine aek_endReadU_mono I.P n₀ north x₀ ψ₀ s _ 3 _ _ h3 ?_
  have hBle : B ≤ Cg * (1 / 32) := by
    rw [hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left (aek_mt_LT_le I.P) hCg0
  have := mul_le_mul_of_nonneg_left hBle hCj0
  linarith

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
