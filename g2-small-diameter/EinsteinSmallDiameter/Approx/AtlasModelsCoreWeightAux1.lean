import EinsteinSmallDiameter.Approx.AtlasModelsCoreBaseAux2

/-!
# Pointwise proofs for the weight lemmas `coH_weight`, `coC_weight`

`ρ` along the honest charts is `g_s max(r_Y, 1)`; along the crude charts it is `g_s λ ĥ(r_Y)` with `λ = 1/(κR)`; hence
`ρ(Φ p)/s = κ max(r', 1)` (honest, exact) and `ρ(Φ p)/s = ĥ(r')/R` (crude), `r' = r_Y(chartY y (wProj p))`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreBaseAux

open Construction Existence Nil Models Construction.AHEndModel

variable {Is : ℕ → ConstructionInput}

theorem coH_rho (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (h4 : 4 ≤ coRX Sf k) {R : ℝ}
    (hR : R ≤ coRX Sf k) (hR1 : 0 ≤ R) (t : EuclideanSpace ℝ (Fin 3)) (u : Yc.ah.Y) (hu : Yc.ah.r u ≤ R + 1) :
    (Sf.datum hI k).ρ (coPsiH hI Sf Yc hY k F q t u) = (Is (k + Sf.N₀)).P.gs * max (Yc.ah.r u) 1 := by
  obtain ⟨hmem, hlt⟩ := coH_mem hI Sf Yc hY k h4 hR hR1
    (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P (coS hI Sf k F q) t)) u hu
  have e : coPsiH hI Sf Yc hY k F q t u = coreMap (Is (k + Sf.N₀)) F ⟨_, hmem⟩ := by
    unfold coPsiH corePsi
    congr 1
    unfold toCoreCover
    rw [dif_pos hmem]
  rw [e]
  have hLb := Lb_ge (Is (k + Sf.N₀)).P
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  show rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) F ⟨_, hmem⟩) = _
  rw [rhoI_core_eq (Is := Is) (k + Sf.N₀) F ⟨_, hmem⟩ (by linarith)]
  show (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm u)) 1 = _
  rw [ycast_r]

theorem coC_rho (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) (t : EuclideanSpace ℝ (Fin 3)) (u : Yc.ah.Y)
    (hu : Yc.ah.r u ≤ R + 1) :
    (Sf.datum hI k).ρ (coPsiC hI Sf Yc hY k F q R t u) =
      (Is (k + Sf.N₀)).P.gs * (1 / (coK hI Sf k F q * R) * hHat Yc.ah (Yc.ah.r u)) := by
  obtain ⟨hmem, hrr, hlt⟩ := coC_mem hI Sf Yc hY k F q hρ hR hκ
    (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P (coS hI Sf k F q) t)) u hu
  have h2 := Yc.ah.two_lt_R₁
  have hR0 : 0 < R := by unfold modelRlo at hR; linarith
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hLb := Lb_ge (Is (k + Sf.N₀)).P
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  have hKpos : 0 < coK hI Sf k F q := by
    rw [coK_eq hI Sf k F q hρ]
    exact one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlam : 1 ≤ 1 / (coK hI Sf k F q * R) :=
    (one_lt_one_div (mul_pos hKpos hR0) hκ).le
  have hh := hHat_ge Yc.ah (Yc.ah.r u)
  have e : coPsiC hI Sf Yc hY k F q R t u = coreMap (Is (k + Sf.N₀)) F ⟨_, hmem⟩ := by
    unfold coPsiC corePsi
    congr 1
    unfold toCoreCover
    rw [dif_pos hmem]
  rw [e]
  show rhoI (Is (k + Sf.N₀)) (coreMap (Is (k + Sf.N₀)) F ⟨_, hmem⟩) = _
  have hmax : max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm
      (yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) u))) 1 =
      1 / (coK hI Sf k F q * R) * hHat Yc.ah (Yc.ah.r u) := by
    rw [ycast_r, hrr]
    apply max_eq_left
    nlinarith
  have hle : (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm
      (yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) u))) 1 ≤
      Scales.Lb (Is (k + Sf.N₀)).P := by
    rw [hmax]; linarith
  rw [rhoI_core_eq (Is := Is) (k + Sf.N₀) F ⟨_, hmem⟩ hle]
  show (Is (k + Sf.N₀)).P.gs * max ((Is (k + Sf.N₀)).AH.r (ycast (hY (k + Sf.N₀)).symm
      (yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) u))) 1 = _
  rw [hmax]

theorem coH_weight_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (h4 : 4 ≤ coRX Sf k)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : R ≤ coRX Sf k) (hR1 : 0 ≤ R) {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (t : EuclideanSpace ℝ (Fin 3)) (w : E4) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    (Sf.datum hI k).ρ (coPsiH hI Sf Yc hY k F q t (chartY y w)) / (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) =
      (coMH hI Sf Yc k F q chartY hc).κ * max (Yc.ah.r (chartY y w)) 1 := by
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hu : Yc.ah.r (chartY y w) ≤ R + 1 := by
    have := (abs_le.1 (hc.2.2.2.2.1 y w)).2
    linarith
  rw [coH_rho hI Sf Yc hY k F q h4 hR hR1 t _ hu]
  have hS : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) = coS hI Sf k F q := rfl
  have hm : 0 < max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : coK hI Sf k F q = 1 / max ((Is (k + Sf.N₀)).AH.r q.1.2) 1 := coK_eq hI Sf k F q hρ
  have hK0 : 0 < coK hI Sf k F q := by rw [hK]; exact one_div_pos.2 hm
  have hK1 : coK hI Sf k F q ≤ 1 := by
    rw [hK]; exact (div_le_one hm).2 (le_max_right _ _)
  have hκ : (coMH hI Sf Yc k F q chartY hc).κ = coK hI Sf k F q := coreMdl_κ _ _ hc hK0 hK1
  rw [hκ, hS, coS_eq hI Sf k F q hρ, hK]
  field_simp

theorem coC_weight_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (k : ℕ)
    (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hρ : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32) {R : ℝ}
    (hR : modelRlo Yc.ah ≤ R) (hκ : coK hI Sf k F q * R < 1) {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y)
    (hc : GoodChartY Yc.ah Cy chartY) (t : EuclideanSpace ℝ (Fin 3)) (w : E4) (y : Yc.ah.Y)
    (hy : Yc.ah.r y ≤ R) {ε : ℝ} (hε : Yc.ah.R₁ + 2 ≤ R * ε) :
    |(Sf.datum hI k).ρ (coPsiC hI Sf Yc hY k F q R t (chartY y w)) / (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) -
      (coMC Yc chartY hc R).κ * max (Yc.ah.r (chartY y w)) 1| ≤ ε := by
  have h2 := Yc.ah.two_lt_R₁
  have hR0 : 0 < R := by unfold modelRlo at hR; linarith
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hr' : Yc.ah.r (chartY y w) ≤ R + 1 := by
    have := (abs_le.1 (hc.2.2.2.2.1 y w)).2
    linarith
  rw [coC_rho hI Sf Yc hY k F q hρ hR hκ t _ hr']
  have hS : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) = coS hI Sf k F q := rfl
  have hs : 0 < coS hI Sf k F q := by
    rw [coS_eq hI Sf k F q hρ]
    exact mul_pos hg (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hκ' : (coMC Yc chartY hc R).κ = 1 / R := by
    apply coreMdl_κ _ _ hc (one_div_pos.2 hR0)
    rw [div_le_one hR0]; unfold modelRlo at hR; linarith
  rw [hκ', hS, (crude_gs_bound hI Sf Yc k F q hρ hR hκ hr').1]
  have e : coS hI Sf k F q * (hHat Yc.ah (Yc.ah.r (chartY y w)) / R) / coS hI Sf k F q -
      1 / R * max (Yc.ah.r (chartY y w)) 1 =
      (hHat Yc.ah (Yc.ah.r (chartY y w)) - max (Yc.ah.r (chartY y w)) 1) / R := by
    field_simp
  rw [e, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
  have := hHat_sub_max_le Yc.ah (Yc.ah.r_nonneg (chartY y w))
  linarith


/-! ### The lemma statements -/

theorem coH_weight_full (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
      ∀ ε : ℝ, Cw * coErr Sf k ≤ ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ∀ p ∈ ball (0 : E7) (1 / 2), |(Sf.datum hI k).ρ ((fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p) ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) p) / (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) -
            (coMH hI Sf Yc k F q chartY hc).κ * max (Yc.ah.r ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) 1| ≤ ε := by
  intro Cy
  obtain ⟨N₁, hN⟩ := co_tail hI
  refine ⟨N₁, 0, fun Sf hT chartY hc k F q hρ R hR1 hR2 hκ ε _ t₀ _ y hy p _ => ?_⟩
  have hR0 : 0 ≤ R := by
    have := Yc.ah.two_lt_R₁; unfold modelRlo at hR1; linarith
  have e := coH_weight_pf hI Sf Yc hY k F q (hN Sf hT.2.2.2 k) hρ hR2 hR0 chartY hc (t₀ + tProj p) (wProj p) y hy
  have hε0 : 0 ≤ ε := by
    have := coErr_nonneg Sf k
    nlinarith
  exact (abs_eq_zero.2 (sub_eq_zero.2 e)).trans_le hε0

theorem coC_weight_full (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cw : ℝ) (Cq : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
      ∀ ε : ℝ, Cw * coErr Sf k ≤ ε → Cq ≤ R * ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ∀ p ∈ ball (0 : E7) (1 / 2), |(Sf.datum hI k).ρ ((fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) p) / (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) -
            (coMC Yc chartY hc R).κ * max (Yc.ah.r ((coMC Yc chartY hc R).chartY y (wProj p))) 1| ≤ ε := by
  intro Cy
  refine ⟨0, 0, Yc.ah.R₁ + 2, fun Sf _ chartY hc k F q hρ R hR1 _ hκ ε _ hε t₀ _ y hy p _ => ?_⟩
  exact coC_weight_pf hI Sf Yc hY k F q hρ hR1 hκ chartY hc (t₀ + tProj p) (wProj p) y hy hε

end CoreBaseAux
end Approx
end EinsteinSmallDiameter
