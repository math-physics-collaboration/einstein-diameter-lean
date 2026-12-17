import EinsteinSmallDiameter.Approx.AtlasModelsCoreBaseAux1

/-!
# Pointwise proofs for the core lemmas M1-H1, M1-C1, M1-H2, M1-C2 and the cover/`ρ` facts used by the weight lemmas

Honest model: `Ψ(t, u) = coreMap F (toCoreCover q (n_x · nScale(s t), ycast⁻¹ u))`; crude model: `u` replaced by
`yCollapse z_x λ u`, `λ = 1/(κR)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreBaseAux

open Construction Existence Nil Models Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {Is : ℕ → ConstructionInput}

theorem zPre_spec (AH : AtiyahHitchinData) (y : AH.Y) (hy : AH.R₁ < AH.r y) :
    AH.R₁ < sqNorm (zPre AH y) ∧ AH.endMap (zPre AH y) = y := by
  have h := AH.endMap_surj y hy
  unfold zPre
  rw [dif_pos h]
  exact h.choose_spec

theorem coY0H_r (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) :
    Yc.ah.r (coY0H Sf Yc hY k q) = (Is (k + Sf.N₀)).AH.r q.1.2 :=
  ycast_r (hY _) _

/-- Crude regime: `R < r_Y(y_x) = max(r_Y(y_x), 1) = 1/κ`. -/
theorem crude_m (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) :
    R < (Is (k + Sf.N₀)).AH.r q.1.2 ∧ max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 = (Is (k + Sf.N₀)).AH.r q.1.2 := by
  have h2 := Yc.ah.two_lt_R₁
  have hR' : 4 < R := by unfold modelRlo at hR; linarith
  have hm : 0 < max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [coK_eq hI Sf k F q hρ, one_div, inv_mul_lt_iff₀ hm, mul_one] at hκ
  have hmax : max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 = (Is (k + Sf.N₀)).AH.r q.1.2 := by
    rcases le_total ((Is (k + Sf.N₀)).AH.r q.1.2) 1 with h | h
    · rw [max_eq_right h] at hκ; linarith
    · exact max_eq_left h
  rw [hmax] at hκ
  exact ⟨hκ, hmax⟩

/-- The end preimage in the crude regime. -/
theorem crude_z (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) :
    Yc.ah.R₁ < sqNorm (coZ Sf Yc hY k q) ∧ Yc.ah.endMap (coZ Sf Yc hY k q) = ycast (hY (k + Sf.N₀)) q.1.2 ∧
      sqNorm (coZ Sf Yc hY k q) = (Is (k + Sf.N₀)).AH.r q.1.2 := by
  obtain ⟨hRm, -⟩ := crude_m hI Sf Yc k F q hρ hR hκ
  have h2 := Yc.ah.two_lt_R₁
  have hy : Yc.ah.R₁ < Yc.ah.r (ycast (hY (k + Sf.N₀)) q.1.2) := by
    rw [ycast_r]; unfold modelRlo at hR; linarith
  obtain ⟨h1, h3⟩ := zPre_spec Yc.ah _ hy
  refine ⟨h1, h3, ?_⟩
  have := Yc.ah.r_endMap _ h1
  rw [h3, ycast_r] at this
  exact this.symm

/-! ### Base points -/

theorem coH_base_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hκ : 1 ≤ coK hI Sf k F q * R) :
    (coPsiH hI Sf Yc hY k F q) 0 (coY0H Sf Yc hY k q) = (Sf.coreMapD hI k F q) ∧
      Yc.ah.r (coY0H Sf Yc hY k q) ≤ R := by
  constructor
  · unfold coPsiH corePsi coY0H SolFamily.coreMapD
    rw [acpt_nScale_zero, acpt_nMul_zero, ycast_symm_cancel]
    congr 1
    unfold toCoreCover
    rw [dif_pos q.2]
  · rw [coY0H_r]
    have hm : 0 < max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [coK_eq hI Sf k F q hρ, one_div, inv_mul_eq_div, le_div_iff₀ hm, one_mul] at hκ
    exact (le_max_left _ _).trans hκ

theorem coC_base_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) :
    (coPsiC hI Sf Yc hY k F q R) 0 (coY0C Sf Yc hY k q R) = (Sf.coreMapD hI k F q) ∧
      Yc.ah.r (coY0C Sf Yc hY k q R) ≤ R := by
  obtain ⟨hRm, hmax⟩ := crude_m hI Sf Yc k F q hρ hR hκ
  obtain ⟨hz1, hz2, hz3⟩ := crude_z hI Sf Yc hY k F q hρ hR hκ
  have h2 := Yc.ah.two_lt_R₁
  have hRm' : Yc.ah.R₁ < R := by unfold modelRlo at hR; linarith
  have hR0 : 0 < R := by linarith
  have hzpos : 0 < sqNorm (coZ Sf Yc hY k q) := by linarith
  have hr0 : Yc.ah.r (coY0C Sf Yc hY k q R) = R := r_yRay Yc.ah _ hzpos hRm'
  refine ⟨?_, hr0.le⟩
  have hcoll : yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) (coY0C Sf Yc hY k q R) =
      ycast (hY (k + Sf.N₀)) q.1.2 := by
    unfold yCollapse
    rw [hr0, hHat_of_ge Yc.ah (by unfold modelRlo at hR; linarith)]
    have hl : 1 / (coK hI Sf k F q * R) * R = (Is (k + Sf.N₀)).AH.r q.1.2 := by
      rw [coK_eq hI Sf k F q hρ, hmax]
      have : 0 < (Is (k + Sf.N₀)).AH.r q.1.2 := by linarith
      field_simp
    rw [hl]
    unfold yRay
    rw [← hz3, div_self hzpos.ne', Real.sqrt_one, one_smul]
    exact hz2
  unfold coPsiC corePsi
  simp only [Function.comp_apply]
  rw [acpt_nScale_zero, acpt_nMul_zero, hcoll, ycast_symm_cancel]
  unfold SolFamily.coreMapD
  congr 1
  unfold toCoreCover
  rw [dif_pos q.2]

/-! ### Membership in the core cover and `ρ` along the charts -/

theorem coH_mem (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (h4 : 4 ≤ coRX Sf k) {R : ℝ} (hR : R ≤ coRX Sf k) (hR1 : 0 ≤ R) (n : E3) (u : Yc.ah.Y) (hu : Yc.ah.r u ≤ R + 1) :
    (n, ycast (hY (k + Sf.N₀)).symm u) ∈ coreCoverOpens (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH ∧
      (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm u)) 1 <
        (Is (k + Sf.N₀)).P.LT / 16 := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hl := (Is (k + Sf.N₀)).P.LT_pos
  have hR0 : 0 ≤ R + 1 := by linarith
  have hr := ycast_r (hY (k + Sf.N₀)).symm u
  have hb := gs_mul_lt Sf k h4 hR
  have hmax : max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm u)) 1 ≤ R + 1 := by
    rw [hr]
    refine max_le hu ?_
    linarith
  have hlt : (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm u)) 1 <
      (Is (k + Sf.N₀)).P.LT / 16 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmax hg.le) hb
  refine ⟨?_, hlt⟩
  show (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm u) < (Is (k + Sf.N₀)).P.r1
  rw [hI.r1_eq]
  have := mul_le_mul_of_nonneg_left (le_max_left ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm u)) 1) hg.le
  linarith

/-- Crude regime: `g_s (λ ĥ(r)) = s ĥ(r)/R ≤ 5s/4` for `r ≤ R + 1`. -/
theorem crude_gs_bound (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (k : ℕ) (F : Fam)
    (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) {r : ℝ} (hr : r ≤ R + 1) :
    (Is (k + Sf.N₀)).P.gs * (1 / (coK hI Sf k F q * R) * hHat Yc.ah r) =
        coS hI Sf k F q * (hHat Yc.ah r / R) ∧
      (Is (k + Sf.N₀)).P.gs * (1 / (coK hI Sf k F q * R) * hHat Yc.ah r) ≤ 5 / 4 * coS hI Sf k F q := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have h2 := Yc.ah.two_lt_R₁
  have hR4 : 4 < R := by unfold modelRlo at hR; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hRm, hmax⟩ := crude_m hI Sf Yc k F q hρ hR hκ
  have hm0 : 0 < (Is (k + Sf.N₀)).AH.r q.1.2 := by linarith
  have e : (Is (k + Sf.N₀)).P.gs * (1 / (coK hI Sf k F q * R) * hHat Yc.ah r) =
      coS hI Sf k F q * (hHat Yc.ah r / R) := by
    rw [coK_eq hI Sf k F q hρ, coS_eq hI Sf k F q hρ, hmax]
    field_simp
  refine ⟨e, ?_⟩
  rw [e]
  have hs : 0 < coS hI Sf k F q := by
    rw [coS_eq hI Sf k F q hρ]
    exact mul_pos hg (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hh : hHat Yc.ah r ≤ R + 1 := by
    refine (hHat_le Yc.ah r).trans (max_le hr ?_)
    unfold modelRlo at hR; linarith
  have : hHat Yc.ah r / R ≤ 5 / 4 := by
    rw [div_le_iff₀ hR0]; linarith
  nlinarith

theorem coC_mem (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) (n : E3) (u : Yc.ah.Y) (hu : Yc.ah.r u ≤ R + 1) :
    (n, (ycast (hY (k + Sf.N₀)).symm ∘ yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R))) u) ∈
        coreCoverOpens (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH ∧
      Yc.ah.r (yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) u) =
        1 / (coK hI Sf k F q * R) * hHat Yc.ah (Yc.ah.r u) ∧
      (Is (k + Sf.N₀)).P.gs * (1 / (coK hI Sf k F q * R) * hHat Yc.ah (Yc.ah.r u)) < (Is (k + Sf.N₀)).P.LT / 8 := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hl := (Is (k + Sf.N₀)).P.LT_pos
  have h2 := Yc.ah.two_lt_R₁
  have hR4 : 4 < R := by unfold modelRlo at hR; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hz1, hz2, hz3⟩ := crude_z hI Sf Yc hY k F q hρ hR hκ
  obtain ⟨hRm, hmax⟩ := crude_m hI Sf Yc k F q hρ hR hκ
  have hzpos : 0 < sqNorm (coZ Sf Yc hY k q) := by linarith
  have hKpos : 0 < coK hI Sf k F q := by
    rw [coK_eq hI Sf k F q hρ]
    exact one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlam : 1 ≤ 1 / (coK hI Sf k F q * R) :=
    (one_lt_one_div (mul_pos hKpos hR0) hκ).le
  have hrr := r_yCollapse Yc.ah _ hzpos hlam u
  obtain ⟨hb1, hb2⟩ := crude_gs_bound hI Sf Yc k F q hρ hR hκ hu
  have hs : coS hI Sf k F q ≤ (Is (k + Sf.N₀)).P.LT / 32 := hρ
  have hlt : (Is (k + Sf.N₀)).P.gs * (1 / (coK hI Sf k F q * R) * hHat Yc.ah (Yc.ah.r u)) <
      (Is (k + Sf.N₀)).P.LT / 8 := by linarith
  refine ⟨?_, hrr, hlt⟩
  show (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm (yCollapse Yc.ah _ _ u)) <
    (Is (k + Sf.N₀)).P.r1
  rw [ycast_r, hrr, hI.r1_eq]
  linarith

/-! ### Smoothness -/

theorem coH_smooth_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (h4 : 4 ≤ coRX Sf k) {R : ℝ}
    (hR : R ≤ coRX Sf k) (hR1 : 0 ≤ R) {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p)
      ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) := by
  have hch : (coMH hI Sf Yc k F q chartY hc).chartY = chartY := rfl
  rw [hch]
  unfold coPsiH corePsi
  refine coreChart_smooth (Is (k + Sf.N₀)) F q (nArg_contDiff _ _ _ _)
    (((ycast_smooth (hY (k + Sf.N₀)).symm).comp ((hc.1 y).comp wProj.contDiff.contMDiff))) ?_
  intro p
  refine (coH_mem hI Sf Yc hY k h4 hR hR1 _ _ ?_).1
  have := hc.2.2.2.2.1 y (wProj p)
  have := (abs_le.1 this).2
  linarith

theorem coC_smooth_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y)
    (hc : GoodChartY Yc.ah Cy chartY) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p)
      ((coMC Yc chartY hc R).chartY y (wProj p))) := by
  have hch : (coMC Yc chartY hc R).chartY = chartY := rfl
  rw [hch]
  have h2 := Yc.ah.two_lt_R₁
  have hR0 : 0 < R := by unfold modelRlo at hR; linarith
  obtain ⟨hz1, hz2, hz3⟩ := crude_z hI Sf Yc hY k F q hρ hR hκ
  have hzpos : 0 < sqNorm (coZ Sf Yc hY k q) := by linarith
  have hKpos : 0 < coK hI Sf k F q := by
    rw [coK_eq hI Sf k F q hρ]
    exact one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlam : 1 ≤ 1 / (coK hI Sf k F q * R) :=
    (one_lt_one_div (mul_pos hKpos hR0) hκ).le
  unfold coPsiC corePsi
  refine coreChart_smooth (Is (k + Sf.N₀)) F q (nArg_contDiff _ _ _ _) ?_ ?_
  · exact (ycast_smooth (hY (k + Sf.N₀)).symm).comp
      ((yCollapse_contMDiff Yc.ah _ hzpos hlam).comp ((hc.1 y).comp wProj.contDiff.contMDiff))
  · intro p
    refine (coC_mem hI Sf Yc hY k F q hρ hR hκ _ _ ?_).1
    have := hc.2.2.2.2.1 y (wProj p)
    have := (abs_le.1 this).2
    linarith


/-! ### The lemma statements (the lemma files reference these) -/

theorem coH_base_full (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        (coPsiH hI Sf Yc hY k F q) 0 (coY0H Sf Yc hY k q) = (Sf.coreMapD hI k F q) ∧ Yc.ah.r (coY0H Sf Yc hY k q) ≤ R := by
  intro Cy
  refine ⟨0, fun Sf _ chartY hc k F q hρ R _ _ hκ => ?_⟩
  exact coH_base_pf hI Sf Yc hY k F q hρ hκ

theorem coC_base_full (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
        (coPsiC hI Sf Yc hY k F q R) 0 (coY0C Sf Yc hY k q R) = (Sf.coreMapD hI k F q) ∧ Yc.ah.r (coY0C Sf Yc hY k q R) ≤ R := by
  intro Cy
  refine ⟨0, fun Sf _ chartY hc k F q hρ R hR1 _ hκ => ?_⟩
  exact coC_base_pf hI Sf Yc hY k F q hρ hR1 hκ

theorem coH_smooth_full (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p) ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) := by
  intro Cy
  obtain ⟨N₁, hN⟩ := co_tail hI
  refine ⟨N₁, fun Sf hT chartY hc k F q hρ R hR1 hR2 _ t₀ _ y hy => ?_⟩
  have hR0 : 0 ≤ R := by
    have := Yc.ah.two_lt_R₁; unfold modelRlo at hR1; linarith
  exact coH_smooth_pf hI Sf Yc hY k F q (hN Sf hT.2.2.2 k) hR2 hR0 chartY hc t₀ y hy

theorem coC_smooth_full (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) := by
  intro Cy
  refine ⟨0, fun Sf _ chartY hc k F q hρ R hR1 _ hκ t₀ _ y hy => ?_⟩
  exact coC_smooth_pf hI Sf Yc hY k F q hρ hR1 hκ chartY hc t₀ y hy

end CoreBaseAux
end Approx
end EinsteinSmallDiameter
