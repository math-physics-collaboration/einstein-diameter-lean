import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCor
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiLeavesAuxIV1
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiLeavesAuxIV2

/-!
# Transitions of the bulkHigh model charts: the six lemmas for `hiMV`, `hiMIV`

`trh_hiV_compat`, `trh_hiIV_compat` ((A4)), `trh_hiV_coinc'`, `trh_hiIV_coinc'` ((B3′)),
`trh_hiV_realize`, `trh_hiIV_realize` ((B4′)): the EXACT statements of the lemmas of `AtlasModelsBulkHighCompat.lean`
and `AtlasModelsBulkHighDeck.lean`, proved here from the generic corollaries (`AtlasModelsTransHiCor`) and the model
facts `trh_model_V`, `trh_model_IV` (`TrhModel`), `trh_hcl_IV` (window lemma for (B3′)). The lemmas are wired by
`:= by exact trh_… hI hF Yc hY C K Kt Cp`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- **M1.** `mdlV` satisfies `TrhModel`: its deleted set IS the union of all planes (`mdlV_L`), and for
`y ∈ B(v, rad v)`, `rad v ≤ dist(v, L)/2`, `dist(y, L) ≥ dist(v, L) − |y − v| ≥ dist(v, L)/2 ≥ 1/(2R)`
(`infDist_le_infDist_add_dist`); allowed maps are `inducedMaps` by definition. -/
theorem trh_model_V (P : Params) (y₀ : H) (s : ℝ) (hs : MdlScale P s) (R : ℝ) :
    TrhModel P y₀ s (mdlV P y₀ s hs) R := by
  refine ⟨fun v hv y hy => ?_, fun g hg => hg⟩
  have h1 := Metric.infDist_le_infDist_add_dist (x := v) (y := y) (s := ⋃ Q ∈ mdlLall P y₀ s, (Q : Set E7))
  have h2 : dist v y < (mdlV P y₀ s hs).rad v := by rw [dist_comm]; exact hy
  have h3 : (mdlV P y₀ s hs).rad v ≤ infDist v (mdlV P y₀ s hs).L / 2 := min_le_right _ _
  have h4 := hv.2
  rw [mdlV_L] at h3 h4
  have e : 1 / (2 * R) = (1 / R) / 2 := by ring
  linarith

/-- **M2.** `mdlIV` (size parameter `min R (modelS t)`, `2 ≤ R`, `t ∈ (0,1]`) satisfies `TrhModel`.
Cluster planes: as M1. Other planes `Q ∈ mdlLall` do not meet `closedBall 0 W`, `W = hiW t = 2S + 4`
(`S = modelS t ≥ 2`): every point of `Q` has norm `> W`, and `‖y‖ ≤ ‖v‖ + 1 ≤ S + 1`, so `dist(y, Q) ≥ S + 3 ≥ 1 ≥
1/(2 min R S)` (`min R S ≥ 2`). Allowed maps: `clusterMaps ⊆ inducedMaps` by definition. (No regime hypothesis needed.) -/
theorem trh_model_IV (P : Params) (y₀ : H) (s : ℝ) (hs : MdlScale P s) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hne : (mdlLcl P y₀ s (hiW t)).Nonempty) {R : ℝ} (hR : 2 ≤ R) :
    TrhModel P y₀ s (mdlIV P y₀ s (hiW t) hs hne) (min R (modelS t)) := by
  exact trh_model_IV' P y₀ s hs ht hne hR

/-- **M3.** `2 ≤ modelS t` for `t ∈ (0, 1]` (`t^{-1/4} ≥ 1`, `Real.one_le_rpow_of_pos_of_le_one_of_nonpos`). -/
theorem trh_modelS_ge {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 2 ≤ modelS t := by
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  unfold modelS
  linarith

/-- **M4 (window lemma).** In the coarse regime `s/L_b < hiC1 t` an induced map moving a
point of norm `≤ R' + 1` (`R' = min R (modelS t)`) to a point of norm `≤ R' + 1` preserves the cluster.
Plan: `g` preserves `mdlLall` (`inducedMaps_L`, field lemma F4) and is an isometry with diagonal linear part, so it maps
a plane with normal pair `(i, j)` (`famIJ`) to a plane with the same normal pair, i.e. of the same family. For `Q` in
the cluster, `dist(g Q, Q) ≤ dist(g Q, g p) + |g p| + |p| + dist(p, Q) ≤ 2(W + S + 1) < 2 L_b/s` (`hiC1`:
`L_b/s > 4W + 1`), while distinct planes of one family are `≥ 2L₂/s = 2L_b/s` apart in a normal coordinate
(`famOff` steps `2`, `L₂ = L₃ = L_b`): `g Q = Q`. Hence `g` maps the cluster union onto itself. -/
theorem trh_hcl_IV (P : Params) (y₀ : H) (s : ℝ) (hs : MdlScale P s) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hreg : s / Scales.Lb P < hiC1 t) (R : ℝ) :
    ∀ g ∈ inducedMaps P y₀ s, ∀ p : E7, ‖p‖ ≤ min R (modelS t) + 1 → ‖g.toFun p‖ ≤ min R (modelS t) + 1 →
      g ∈ clusterMaps P y₀ s (hiW t) := by
  exact TrhIV.hcl_IV' P y₀ s hs ht hreg R

theorem trh_hiV_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cc * hiErr Sf k ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R ε := by
  obtain ⟨N₁, Cc, H⟩ := trh_compat_gen hI hF
  exact ⟨N₁, Cc, fun Sf hT k p₀ hreg R hR1 hR2 ε hε =>
    H Sf hT.2.2.2 k p₀ hreg (hiMV hI Sf k p₀) R (trh_model_V _ _ _ _ R)
      (by linarith [four_lt_modelRlo Yc.ah]) hR2 ε hε⟩

theorem trh_hiIV_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cc * hiErr Sf k ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) ε := by
  obtain ⟨N₁, Cc, H⟩ := trh_compat_gen hI hF
  refine ⟨N₁, Cc, fun Sf hT k p₀ hreg t ht _ hne R hR1 hR2 ε hε => ?_⟩
  have hR : 2 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  exact H Sf hT.2.2.2 k p₀ hreg (hiMIV hI Sf k p₀ t hne) (min R (modelS t))
    (trh_model_IV _ _ _ _ ht hne hR) (le_min hR (trh_modelS_ge ht)) ((min_le_left _ _).trans hR2) ε hε

theorem trh_hiV_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ w ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v / 2),
          ∀ q ∈ ball w ((hiMV hI Sf k p₀).rad w/2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w q →
          ∃ g ∈ (hiMV hI Sf k p₀).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cd, H⟩ := trh_coinc_gen hI hF
  exact ⟨N₁, Cd, fun Sf hT k p₀ hreg R hR1 hR2 ε hε =>
    H Sf hT.2.2.2 k p₀ hreg (hiMV hI Sf k p₀) R (trh_model_V _ _ _ _ R)
      (by linarith [four_lt_modelRlo Yc.ah]) hR2 (fun g hg _ _ _ => hg) ε hε⟩

theorem trh_hiIV_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ w ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2),
          ∀ q ∈ ball w ((hiMIV hI Sf k p₀ t hne).rad w/2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w q →
          ∃ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cd, H⟩ := trh_coinc_gen hI hF
  refine ⟨N₁, Cd, fun Sf hT k p₀ hreg t ht hct hne R hR1 hR2 ε hε => ?_⟩
  have hR : 2 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  exact H Sf hT.2.2.2 k p₀ hreg (hiMIV hI Sf k p₀ t hne) (min R (modelS t))
    (trh_model_IV _ _ _ _ ht hne hR) (le_min hR (trh_modelS_ge ht)) ((min_le_left _ _).trans hR2)
    (trh_hcl_IV _ _ _ (hi_scale hI Sf k p₀) ht hct R) ε hε

theorem trh_hiV_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ g ∈ (hiMV hI Sf k p₀).allowed, g.toFun v ∈ (hiMV hI Sf k p₀).Adm R → ‖g.toFun v - v‖ ≤ R →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMV hI Sf k p₀).rad v / 2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball v ((hiMV hI Sf k p₀).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMV hI Sf k p₀).rad v / 2)) := by
  obtain ⟨N₁, Cd, H⟩ := trh_realize_gen hI hF
  exact ⟨N₁, Cd, fun Sf hT k p₀ hreg R hR1 hR2 ε hε =>
    H Sf hT.2.2.2 k p₀ hreg (hiMV hI Sf k p₀) R (trh_model_V _ _ _ _ R)
      (by linarith [four_lt_modelRlo Yc.ah]) hR2 ε hε⟩

theorem trh_hiIV_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, g.toFun v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) → ‖g.toFun v - v‖ ≤ (min R (modelS t)) →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) := by
  obtain ⟨N₁, Cd, H⟩ := trh_realize_gen hI hF
  refine ⟨N₁, Cd, fun Sf hT k p₀ hreg t ht _ hne R hR1 hR2 ε hε => ?_⟩
  have hR : 2 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  exact H Sf hT.2.2.2 k p₀ hreg (hiMIV hI Sf k p₀ t hne) (min R (modelS t))
    (trh_model_IV _ _ _ _ ht hne hR) (le_min hR (trh_modelS_ge ht)) ((min_le_left _ _).trans hR2) ε hε

end Approx
end EinsteinSmallDiameter
