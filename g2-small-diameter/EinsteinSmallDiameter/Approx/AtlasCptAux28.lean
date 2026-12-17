import EinsteinSmallDiameter.Approx.AtlasCptAux27

/-!
# Core compact pieces: the lemma `coreCpt_raw_late`

`coreCpt_raw_late'` has the statement of the lemma of `AtlasFamilyLeavesCpt.lean`; the proof specialises
`AtlasEndRawAux16.appRaw_generic` to the chart `cptPhi` (constants `A₀ = (2c₀)⁻³A₁`, `A = 2A₀ + 1`).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt28

open Construction Existence AHEndModel Models Phi1RR2 AtlasCpt15 AtlasCpt16 AtlasCpt17 AtlasCpt18 AtlasCpt19 AtlasCpt20
  AtlasCpt21 AtlasCpt22 AtlasCpt23 AtlasCpt27 Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Geometry of the squashed chart on `B(0, 2c₀)` for a valid piece. -/
theorem cptPhi_eq_ball (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK I c₀ Cy B)
    {q : E8} (hq : q ∈ coreCptKp I c₀ B) {p : E7} (hp : ‖p‖ < 2 * c₀) :
    (cptPhi I c₀ B q p).1 = coreCptRaw I B q p ∧ I.P.gs * I.AH.r (cptPhi I c₀ B q p).1.2 < Scales.rc I.P ∧
    (cptPhi I c₀ B q p).1.2 = cptChartY I B (q37 q + (q 7 / I.P.gs) • v37 p) := by
  have hc2 : 0 < 2 * c₀ := by linarith [hB.1.1]
  have h := acpt_Phi_val I hB.1 hB.2.1 hB.2.2.1 hc2 (le_refl _) q p
  have hs : sqBall (2 * c₀) p = p := acpt_sqBall_eq hc2 hp.le
  have h1 : (cptPhi I c₀ B q p).1 = coreCptRaw I B q p := by
    unfold cptPhi; rw [h.1, hs]
  refine ⟨h1, ?_, ?_⟩
  · have := h.2; rw [hs] at this; rw [h1]; exact this
  · rw [h1]
    show cptChartY I B (sqBall B.δz (q37 q) + (sqIcc B.s₁ B.s₂ (q 7) / I.P.gs) • v37 p) = _
    rw [acpt_sqBall_eq hB.1.2.2.1 hq.2.1, acpt_sqIcc_eq hB.2.2.1 hq.2.2.1]

theorem coreCpt_raw_late' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cC > 0, ∀ c₀ ∈ Set.Ioc 0 cC, ∀ Cy : ℝ, ∃ A K₀, 0 < A ∧ ∀ k, K₀ ≤ k → ∀ B : CoreCptPiece (Is (k + Sf.N₀)),
      CoreCptPieceOK (Is (k + Sf.N₀)) c₀ Cy B → ∀ q ∈ coreCptKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreCptPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreCptPsi (Is (k + Sf.N₀)) c₀ B q) raw := by
  obtain ⟨cR, hcR, hrho⟩ := acpt_rho hI Sf Yc hY
  obtain ⟨δ, hδ0, hg0⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
      (1 / 2) * formInner w v v ≤ formInner (w + η) v v :=
    fun w η hw hη => ⟨(hg0 w η hw hη).1, fun v => ((hg0 w η hw hη).2 v).1⟩
  refine ⟨min (1 / 8) cR, lt_min (by norm_num) hcR, fun c₀ hc₀ Cy => ?_⟩
  have hc0 : 0 < c₀ := hc₀.1
  have hc8 : c₀ ≤ 1 / 8 := hc₀.2.trans (min_le_left _ _)
  have hcR' : c₀ ∈ Set.Ioc 0 cR := ⟨hc0, hc₀.2.trans (min_le_right _ _)⟩
  have hc2 : 0 < 2 * c₀ := by positivity
  obtain ⟨A₁, hA₁, hU⟩ := acpt_unit_refPhi hI c₀ hc0 hc8 Cy
  set lam : ℝ := (2 * c₀)⁻¹ with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, one_le_inv₀ hc2]; linarith
  have hlampos : 0 < lam := by positivity
  have hlc : lam * (2 * c₀) = 1 := by rw [hlam]; field_simp
  set A₀ : ℝ := lam ^ 3 * A₁ with hA₀def
  have hA₀ : 0 < A₀ := by positivity
  have hε : Filter.Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) Filter.atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have htend : Filter.Tendsto (fun k => (Sf.S k).err) Filter.atTop (nhds 0) :=
    (cpt_xlog_tendsto Sf.C hε).congr (fun k => (Sf.err_eq k).symm)
  set Mc : ℝ := |Sf.K A₀| * (2 * c₀)⁻¹ ^ 3 + 1 with hMc
  have hMc0 : 0 < Mc := by positivity
  have hthr : 0 < min δ (1 / Mc) := lt_min hδ0 (by positivity)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 htend) (min δ (1 / Mc)) hthr)
  refine ⟨2 * A₀ + 1, K₀, by positivity, fun k hk B hB q hq => ?_⟩
  have herr : |(Sf.S k).err| < min δ (1 / Mc) := by
    have := hK₀ k hk
    rwa [Real.dist_eq, sub_zero] at this
  have hδ' : (Sf.S k).err ≤ δ := (le_abs_self _).trans (herr.le.trans (min_le_left _ _))
  have hlate : Sf.K A₀ * (Sf.S k).err * (2 * c₀)⁻¹ ^ 3 ≤ 1 := by
    have h1 : |(Sf.S k).err| ≤ 1 / Mc := herr.le.trans (min_le_right _ _)
    have h2 : Sf.K A₀ * (Sf.S k).err * (2 * c₀)⁻¹ ^ 3 ≤ |Sf.K A₀| * |(Sf.S k).err| * (2 * c₀)⁻¹ ^ 3 := by
      have := (le_abs_self (Sf.K A₀ * (Sf.S k).err))
      rw [abs_mul] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine h2.trans ?_
    have h3 : |Sf.K A₀| * |(Sf.S k).err| * (2 * c₀)⁻¹ ^ 3 = (|Sf.K A₀| * (2 * c₀)⁻¹ ^ 3) * |(Sf.S k).err| := by ring
    rw [h3]
    calc (|Sf.K A₀| * (2 * c₀)⁻¹ ^ 3) * |(Sf.S k).err| ≤ Mc * (1 / Mc) := by
          gcongr
          · linarith [hMc]
      _ = 1 := by field_simp
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.1.2.2.2.1 hq.2.2.1.1
  have hU' := hU (k + Sf.N₀) B hB q hq
  have hΦ := acpt_Phi_smooth (Is (k + Sf.N₀)) hB.1 hB.2.1 hB.2.2.1 hc2 (le_refl _) q
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ (cptPhi (IK Sf k) c₀ B q) := hΦ
  have hgs := (IK Sf k).P.gs_pos
  -- reading of φ_prod on B(0, 2c₀)
  set Fu : E7 → Alt 3 := fun y => (2 * c₀ * q 7)⁻¹ ^ 3 • chartReading
      (fun y => coreCptRaw (Is (k + Sf.N₀)) B q ((2 * c₀) • y)) (phiProdX (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) y
      with hFu
  have hread : ∀ p ∈ ball (0 : E7) (2 * c₀), (q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p = Fu (lam • p) :=
    fun p hp => acpt_cover_reading2 (hI := hI) hc0 hc8 (k + Sf.N₀) hB hq (mem_ball_zero_iff.1 hp)
  have hmem : ∀ p ∈ ball (0 : E7) (2 * c₀), lam • p ∈ ball (0 : E7) 1 := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlampos]
    calc lam * ‖p‖ < lam * (2 * c₀) := by gcongr
      _ = 1 := hlc
  have hC : ContDiffOn ℝ 3 (fun p => (q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p) (ball 0 (2 * c₀)) := by
    have h1 : ContDiffOn ℝ 3 (fun p => Fu (lam • p)) (ball (0 : E7) (2 * c₀)) :=
      hU'.1.comp (contDiff_const_smul lam).contDiffOn (fun p hp => hmem p hp)
    exact h1.congr (fun p hp => hread p hp)
  have hH : holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p => (q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p) ≤ ENNReal.ofReal A₀ := by
    have hcongr : holderENormOn 3 0 (ball (0 : E7) (2 * c₀)) (fun p => (q 7)⁻¹ ^ 3 • chartReading
        (cptPhi (IK Sf k) c₀ B q) (phiProd (IK Sf k).P (IK Sf k).AH) p) =
        holderENormOn 3 0 (ball (0 : E7) (2 * c₀)) (fun p => Fu (lam • p)) :=
      holderENormOn_congr_X1 3 _ isOpen_ball _ _ (fun v hv => hread v hv)
    rw [hcongr]
    have hmax : max 1 (lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ))) = lam ^ 3 := by
      have : lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)) = lam ^ 3 := by
        simp [Real.rpow_natCast]
      rw [this]
      exact max_eq_right (one_le_pow₀ hlam1)
    calc holderENormOn 3 0 (ball (0 : E7) (2 * c₀)) (fun p => Fu (lam • p)) ≤
        ENNReal.ofReal (max 1 (lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) *
          holderENormOn 3 0 (ball (0 : E7) (lam * (2 * c₀))) Fu := holderENormOn_comp_smul 3 0 hlampos Fu
      _ ≤ ENNReal.ofReal (lam ^ 3) * ENNReal.ofReal A₁ := by
          rw [hmax, hlc]
          gcongr
          exact hU'.2.1
      _ = ENNReal.ofReal (lam ^ 3 * A₁) := (ENNReal.ofReal_mul (by positivity)).symm
  have hM : ∀ p ∈ ball (0 : E7) (2 * c₀), ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame ((q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
        (phiProd (IK Sf k).P (IK Sf k).AH) p) v‖ ^ 2 := by
    intro p hp v
    rw [hread p hp]
    refine le_trans ?_ ((hU'.2.2 _ (hmem p hp)).2 v)
    refine mul_le_mul_of_nonneg_right (inv_anti₀ hA₁ ?_) (by positivity)
    exact le_mul_of_one_le_left hA₁.le (one_le_pow₀ hlam1)
  have hP : ∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive ((q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p) := by
    intro p hp
    rw [hread p hp]
    exact (hU'.2.2 _ (hmem p hp)).1
  -- region
  have hreg : ∀ p ∈ ball (0 : E7) (2 * c₀),
      (IK Sf k).P.gs * (IK Sf k).AH.r (cptPhi (IK Sf k) c₀ B q p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      2 * c₀ * q 7 ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (cptPhi (IK Sf k) c₀ B q p).1.2) := by
    intro p hp
    have hpn := mem_ball_zero_iff.1 hp
    obtain ⟨-, hlt, hch⟩ := cptPhi_eq_ball (IK Sf k) hB hq hpn
    have hrc : 0 < Scales.rc (IK Sf k).P := by unfold Scales.rc; exact div_pos (IK Sf k).P.LT_pos (by norm_num)
    refine ⟨by linarith, ?_⟩
    obtain ⟨-, hrh, hlow, -⟩ := hrho c₀ hcR' Cy k B hB q hq p hpn
    rw [hch]
    have hm : max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r
        (cptChartY (IK Sf k) B (q37 q + (q 7 / (IK Sf k).P.gs) • v37 p))) =
        (IK Sf k).P.gs * max ((IK Sf k).AH.r
          (cptChartY (IK Sf k) B (q37 q + (q 7 / (IK Sf k).P.gs) • v37 p))) 1 := by
      rw [mul_max_of_nonneg _ _ hgs.le, mul_one, max_comm]
    rw [hm, ← hrh]
    nlinarith
  obtain ⟨hcd, hhd, hpm, hinv⟩ := EinsteinSmallDiameter.Approx.appRaw_generic Sf k hc0 (by linarith : c₀ ≤ 1 / 2) hA₀ hq7 hg hδ' hlate
    B.F (cptPhi (IK Sf k) c₀ B q) hΦ' hreg hC hH hM hP
    (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) B.F) (Sf.S k).φ) rfl
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k B.F) := coreMap_smooth _ B.F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k B.F) := coreMap_localDiffeo _ B.F
  have hρ0 : (Sf.datum hI k).ρ (coreCptPsi (IK Sf k) c₀ B q 0) = q 7 := hq.2.2.2.symm
  have hpsi : ∀ v, coreCptPsi (IK Sf k) c₀ B q v = Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q (sqBall c₀ v)) := by
    intro v
    have hn := acpt_sqBall_norm_le hc0 v
    have e1 : sqBall (2 * c₀) (sqBall c₀ v) = sqBall c₀ v := acpt_sqBall_eq hc2 (by linarith)
    unfold cptPhi
    rw [e1]
    exact coreCptPsi_eq_raw _ c₀ B q v
  have hs0 : sqBall c₀ (0 : E7) = 0 := acpt_sqBall_eq hc0 (by simp [hc0.le])
  have hx0 : coreCptPsi (IK Sf k) c₀ B q 0 = Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q 0) := by
    rw [hpsi 0, hs0]
  have hread_app : ∀ p, (q 7)⁻¹ ^ 3 • chartReading (fun w => Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q w))
      (Sf.datum hI k).φ p = (q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) B.F) (Sf.S k).φ) p := by
    intro p
    have := apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k B.F) hf0
      (cptPhi (IK Sf k) c₀ B q) hΦ' (Sf.datum hI k).φ p
    exact congrArg (fun z => (q 7)⁻¹ ^ 3 • z) this
  refine ⟨fun w => Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q w), ?_⟩
  refine ⟨fun v => hpsi v, hx0.symm, (hf0.comp hΦ').contMDiffOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hd1 : MDifferentiableAt 𝓘₇ 𝓘₇ (Sf.coreMapD hI k B.F) (cptPhi (IK Sf k) c₀ B q p) :=
      (hf0.mdifferentiable (by simp)) _
    have hd2 : MDifferentiableAt 𝓘₇ 𝓘₇ (cptPhi (IK Sf k) c₀ B q) p := (hΦ'.mdifferentiable (by simp)) _
    have := mfderiv_comp p hd1 hd2
    show (mfderiv 𝓘₇ 𝓘₇ (Sf.coreMapD hI k B.F ∘ cptPhi (IK Sf k) c₀ B q) p).IsInvertible
    rw [this]
    exact (hld.isInvertible_mfderiv (by simp) _).comp (hinv p hp)
  · rw [hρ0]
    simp only [hread_app]
    exact hcd
  · rw [hρ0]
    have e : (fun p => (q 7)⁻¹ ^ 3 • chartReading (fun w => Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q w))
        (Sf.datum hI k).φ p) = fun p => (q 7)⁻¹ ^ 3 • chartReading (cptPhi (IK Sf k) c₀ B q)
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) B.F) (Sf.S k).φ) p := funext hread_app
    rw [e]
    exact hhd.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro p hp
    rw [hρ0]
    simp only [hread_app]
    obtain ⟨hpos, hmet⟩ := hpm p hp
    refine ⟨hpos, fun v => (le_trans ?_ (hmet v))⟩
    gcongr
    linarith
  · intro p hp
    rw [hρ0]
    obtain ⟨-, -, h3, h4⟩ := hrho c₀ hcR' Cy k B hB q hq p (mem_ball_zero_iff.1 hp)
    have hh := cptPhi_eq_ball (IK Sf k) hB hq (mem_ball_zero_iff.1 hp)
    have hv : (Sf.datum hI k).ρ (Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q p)) =
        rhoI (IK Sf k) (coreMap (IK Sf k) B.F (toCoreCover (IK Sf k) B.d (coreCptRaw (IK Sf k) B q p))) := by
      have := hh.1
      unfold cptPhi
      rw [acpt_sqBall_eq hc2 (mem_ball_zero_iff.1 hp).le]
      rfl
    show q 7 / 2 ≤ (Sf.datum hI k).ρ (Sf.coreMapD hI k B.F (cptPhi (IK Sf k) c₀ B q p)) ∧ _
    rw [hv]
    exact ⟨h3, h4⟩

end AtlasCpt28
end Approx
end EinsteinSmallDiameter
