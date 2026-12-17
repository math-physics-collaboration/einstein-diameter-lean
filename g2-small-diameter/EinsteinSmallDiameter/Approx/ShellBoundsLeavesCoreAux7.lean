import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux6

/-!
# Helpers 7: the `Θ`-term of the shell torsion in an admissible chart (main lemma)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblkx_theta_chart (Kc : ℝ → ℝ) (hKc : ∀ A, 0 ≤ Kc A) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∃ Kθ : ℝ → ℝ, (∀ A, 0 ≤ Kθ A) ∧
      ∀ (I : ConstructionInput) (om3 : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (lo hi c e : ℝ),
      0 < c → 0 ≤ e → e ≤ 1 → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om3 → (∀ q, IsPositive (atPoint om3 q)) →
      (∀ q, formNorm (atPoint (phiProd I.P I.AH) q) (atPoint om3 q - atPoint (phiProd I.P I.AH) q) ≤ δ₂) →
      CoreChartSmall I Kc lo hi (fun q ↦ (atPoint om3 q - atPoint (phiProd I.P I.AH) q : Alt 3)) 3 e →
      CoreChartSmall I Kθ lo hi
        (fun q ↦ (c • Theta (atPoint om3 q) - c • Theta (atPoint (phiProd I.P I.AH) q) : Alt 4)) 2 (c * e) := by
  obtain ⟨δ₂, hδ₂, hbd⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hex : ∀ A : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ {s : Set E7}, IsOpen s → ∀ {a b : E7 → Alt 3}, ContDiffOn ℝ 2 a s →
      ContDiffOn ℝ 2 b s → (∀ y ∈ s, a y ∈ AtlasPartsAux5.apa5Adm (2 * max (max A 1) ((max A 1) ^ 4))) →
      (∀ y ∈ s, b y ∈ AtlasPartsAux5.apa5Adm (2 * max (max A 1) ((max A 1) ^ 4))) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A) ∧
        ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A)) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A) ∧
        ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A)) →
      holderENormOn 2 0 s (fun x => Theta (a x) - Theta (b x)) ≤
        ENNReal.ofReal Cθ * holderENormOn 2 0 s (fun x => a x - b x) := fun A ↦
    AtlasPartsAux5.apa5_theta_comp (2 * max (max A 1) ((max A 1) ^ 4))
      (B := max A 1 + Kc A) (add_nonneg (le_trans zero_le_one (le_max_right _ _)) (hKc A))
  choose Cθ hCθ0 hCθ using hex
  refine ⟨δ₂, hδ₂, fun A ↦ 5 * Cθ A * Kc A, fun A ↦ mul_nonneg (mul_nonneg (by norm_num) (hCθ0 A).le) (hKc A), ?_⟩
  intro I om3 lo hi c e hc he he1 hsm hpos hpt hcl Φ s A hs hΦ hr hA1 hA2 hP
  have hApos : 0 < A := ShellReduceAux8.pos_of_holder (mem_ball_self one_pos) (hP 0 (mem_ball_self one_pos)) hA1
  have hA'pos : 0 < max A 1 := lt_max_of_lt_right one_pos
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  set a : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p with ha
  set η : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 •
    chartReading Φ (fun q ↦ (atPoint om3 q - atPoint (phiProd I.P I.AH) q : Alt 3)) p with hη
  set b : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading Φ om3 p with hb
  have hbab : ∀ p, b p = a p + η p := by
    intro p
    simp only [hb, ha, hη, ← smul_add]
    rw [← sblkx_reading_add]
  have hcl' := hcl Φ s A hs hΦ hr hA1 hA2 hP
  have hinv : ∀ p ∈ ball (0 : E7) 1, (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p).IsInvertible :=
    fun p hp ↦ sblkx_inv_of_reading Φ _ p hs (hP p hp)
  have hηsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint om3 q - atPoint (phiProd I.P I.AH) q : Alt 3)) := by
    have := hsm.add (phiProd_smooth I.P I.AH).neg
    have e' : (fun q ↦ (atPoint om3 q - atPoint (phiProd I.P I.AH) q : Alt 3)) =
        om3 + -phiProd I.P I.AH := funext fun q ↦ sub_eq_add_neg _ _
    rw [e']; exact this
  have hacd : ContDiff ℝ ∞ a := (ss_contDiff_chartReading Φ hΦ _ (phiProd_smooth I.P I.AH)).const_smul _
  have hηcd : ContDiff ℝ ∞ η := (ss_contDiff_chartReading Φ hΦ _ hηsm).const_smul _
  have hbcd : ContDiff ℝ ∞ b := (ss_contDiff_chartReading Φ hΦ _ hsm).const_smul _
  have hpt' : ∀ p ∈ ball (0 : E7) 1, formNorm (a p) (η p) ≤ δ₂ := by
    intro p hp
    have e1 : a p = s⁻¹ ^ 3 • pullAlt (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p) (atPoint (phiProd I.P I.AH) (Φ p)) := rfl
    have e2 : η p = s⁻¹ ^ 3 • pullAlt (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p)
        (atPoint om3 (Φ p) - atPoint (phiProd I.P I.AH) (Φ p)) := rfl
    have h := sblkx_formNorm_reading (hinv p hp) (w := atPoint (phiProd I.P I.AH) (Φ p))
      (apa_phiProd_pos I.P I.AH (Φ p)) (atPoint om3 (Φ p) - atPoint (phiProd I.P I.AH) (Φ p)) hs
    rw [e1, e2, h]
    exact hpt _
  have hnorm : ∀ v : E7, ∀ w : Alt 3, Assembly.formInner w v v = ‖frame w v‖ ^ 2 := fun v w ↦ by
    rw [Assembly.formInner_apply, real_inner_self_eq_norm_sq]
  have hadma : ∀ p ∈ ball (0 : E7) 1, a p ∈ AtlasPartsAux5.apa5Adm (max (max A 1) ((max A 1) ^ 4)) := by
    intro p hp
    have hn : ‖a p‖ ≤ A := by
      have h1 := (apa_enorm_le_holder 3 0 a hp).trans hA1
      rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hApos.le] at h1
    exact AtlasPartsAux5.apa5_adm_of_lower (hP p hp) hA'pos (hn.trans (le_max_left _ _)) (fun v ↦
      le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hApos (le_max_left _ _)) (by positivity)) (hA2 p hp v))
  have hadmb : ∀ p ∈ ball (0 : E7) 1, b p ∈ AtlasPartsAux5.apa5Adm (2 * max (max A 1) ((max A 1) ^ 4)) := by
    intro p hp
    have hC0 : 0 < max (max A 1) ((max A 1) ^ 4) := lt_max_of_lt_left hA'pos
    obtain ⟨hpb, hbd'⟩ := hbd (a p) (η p) (hP p hp) (hpt' p hp)
    rw [← hbab] at hpb hbd'
    refine ⟨hpb, fun v ↦ ⟨?_, ?_⟩⟩
    · have h1 := (hbd' v).1
      have h2 := ((hadma p hp).2 v).1
      rw [hnorm, hnorm] at h1
      rw [show (2 * max (max A 1) ((max A 1) ^ 4))⁻¹ = (1 / 2) * (max (max A 1) ((max A 1) ^ 4))⁻¹ by
        field_simp]
      nlinarith
    · have h1 := (hbd' v).2
      have h2 := ((hadma p hp).2 v).2
      rw [hnorm, hnorm] at h1
      nlinarith
  have hDa : ∀ y ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A) ∧
      ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A) := by
    intro y hy
    have hle : ENNReal.ofReal A ≤ ENNReal.ofReal (max A 1 + Kc A) :=
      ENNReal.ofReal_le_ofReal (by linarith [le_max_left A 1, hKc A])
    exact ⟨((AtlasPartsAux4.apa4_it_le 3 0 a (j := 1) (by norm_num) hy).trans hA1).trans hle,
      ((AtlasPartsAux4.apa4_it_le 3 0 a (j := 2) (by norm_num) hy).trans hA1).trans hle⟩
  have hDη : ∀ y ∈ ball (0 : E7) 1, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i η y‖ₑ ≤ ENNReal.ofReal (Kc A) := by
    intro y hy i hi
    refine ((AtlasPartsAux4.apa4_it_le 3 0 η hi hy).trans hcl').trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [hKc A]
  have hDb : ∀ y ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A) ∧
      ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal (max A 1 + Kc A) := by
    intro y hy
    have hbe : b = a + η := funext hbab
    have key : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i b y‖ₑ ≤ ENNReal.ofReal A + ENNReal.ofReal (Kc A) := by
      intro i hi
      rw [hbe, iteratedFDeriv_add_of_contDiff (hacd.of_le (by norm_num))
        (hηcd.of_le (by norm_num)) i le_rfl y (by simp)]
      refine (enorm_add_le _ _).trans (add_le_add ?_ (hDη y hy i (by omega)))
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact ((AtlasPartsAux4.apa4_it_le 3 0 a (j := 0) (by norm_num) hy).trans hA1)
      · exact ((AtlasPartsAux4.apa4_it_le 3 0 a (j := i) (by omega) hy).trans hA1)
    have hsum : ENNReal.ofReal A + ENNReal.ofReal (Kc A) ≤ ENNReal.ofReal (max A 1 + Kc A) := by
      rw [← ENNReal.ofReal_add hApos.le (hKc A)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left A 1])
    exact ⟨(key 1 (by norm_num)).trans hsum, (key 2 le_rfl).trans hsum⟩
  have hθ := hCθ A (s := ball (0 : E7) 1) isOpen_ball (a := b) (b := a)
    (hbcd.of_le (by norm_num)).contDiffOn (hacd.of_le (by norm_num)).contDiffOn
    hadmb (fun p hp ↦ AtlasPartsAux5.apa5_adm_mono (lt_max_of_lt_left hA'pos) (by
      have : 0 < max (max A 1) ((max A 1) ^ 4) := lt_max_of_lt_left hA'pos
      linarith) (hadma p hp)) hDb hDa
  -- the reading of the `Θ`-term
  have hread : ∀ p ∈ ball (0 : E7) 1,
      s⁻¹ ^ 4 • chartReading Φ
        (fun q ↦ (c • Theta (atPoint om3 q) - c • Theta (atPoint (phiProd I.P I.AH) q) : Alt 4)) p =
      c • (Theta (b p) - Theta (a p)) := by
    intro p hp
    exact AtlasPartsAux7b.apa7_read_id' _ (hinv p hp) (hpos (Φ p)) (apa_phiProd_pos I.P I.AH (Φ p)) c hs rfl rfl
  have hη_eq : (fun x ↦ b x - a x) = η := by
    funext x; rw [hbab]; abel
  rw [holderENormOn_congr_open 2 0 isOpen_ball hread]
  have hfun : (fun p ↦ c • (Theta (b p) - Theta (a p))) = c • (fun p ↦ Theta (b p) - Theta (a p)) := rfl
  rw [hfun]
  refine (apa_holder_smul 2 0 _ _ hc).trans ?_
  have hlow := sblkx_hold_lower (mul_nonneg (hKc A) he) hcl'
  rw [hη_eq] at hθ
  calc ENNReal.ofReal c * holderENormOn 2 0 (ball (0 : E7) 1) (fun p ↦ Theta (b p) - Theta (a p))
      ≤ ENNReal.ofReal c * (ENNReal.ofReal (Cθ A) * holderENormOn 2 0 (ball (0 : E7) 1) η) :=
        mul_le_mul_right hθ _
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (Cθ A) * ENNReal.ofReal (5 * (Kc A * e))) :=
        mul_le_mul_right (mul_le_mul_right hlow _) _
    _ = ENNReal.ofReal (5 * Cθ A * Kc A * (c * e)) := by
        rw [← ENNReal.ofReal_mul (hCθ0 A).le, ← ENNReal.ofReal_mul hc.le]
        congr 1; ring

end Approx
end EinsteinSmallDiameter
