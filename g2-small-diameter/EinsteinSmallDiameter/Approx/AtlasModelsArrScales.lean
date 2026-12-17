import EinsteinSmallDiameter.Approx.AtlasModelsDefsBulkLow
import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux6
import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux7

/-!
# Scale and existence lemmas of M2 and M3

Facts used: `ρ = min(max(r, g_s), L_b)`, `L_b/L_T = √(5(N + N₁')/3)`, `g_s/L_T = 3/(2π(N + N₁'))` (`FamilyScales`),
`R = R₁ g_s` (`FamilyScales.R_eq`), `bulkMap_onto`, `16 R < L_T`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **NS1.** `modelS t ≥ 2` for `t ∈ (0, 1]` (`t^{-1/4} ≥ 1`). -/
theorem modelS_ge_two {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 2 ≤ modelS t := by
  exact ars_modelS_ge_two ht

/-- **NS2.** `modelS` is antitone on `(0, ∞)`. -/
theorem modelS_anti {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') : modelS t' ≤ modelS t := by
  exact ars_modelS_anti ht htt

/-- **NS3.** `nearT0 R₁ > 0`. -/
theorem nearT0_pos (R₁ : ℝ) (h : 0 < R₁) : 0 < nearT0 R₁ := by
  exact ars_nearT0_pos R₁ h

/-- **NS4.** Every point of `H` has an array frame: `q` a plane realising `rmin` (the infimum over
`PlaneIdx` is attained: only finitely many planes within any distance, `Construction.Tubes`), `F = q.F`, `(a₀, b₀, c₀)` its
labels, `(a₁, b₁)` odd with `|y'² − a₀ − a₁| ≤ 1`, `|y'³ − b₀ − b₁| ≤ 1` for `y' = Φ_F⁻¹ y₀`, and `X` the exponential
coordinate of `y'` around `o` (`hExpAt P o` is a bijection `E6 → H`: solve the closed form `abxCFt` triangularly);
`X¹ = L₂(y'² − o²)` (E6 index 1), `X² = L₃(y'³ − o³)`. -/
theorem arr_frame (P : Params) (y₀ : H) : ∃ fr : ArrFrame, ArrFrameAt P y₀ fr := by
  exact ars_arr_frame P y₀

/-- **NS5.** In the near region below the threshold the point is in the bulk: `ρ(x) > g_s/t ≥ g_s/nearT0 >
R₁ g_s`, and `ρ ≤ L_T/32 < L_b` gives `r(x) ≥ ρ(x)` (`ρ = max(r, g_s)` with `ρ > g_s`), then `bulkMap_onto`. -/
theorem near_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (R₁ : ℝ) (hR₁ : ∀ N, (Is N).P.R = R₁ * (Is N).P.gs)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (htN : t < nearT0 R₁) (k : ℕ) (x : (Sf.datum hI k).M)
    (hx : RegNear hI Sf k t x) : ∃ p₀ : BulkCover (Is (k + Sf.N₀)).D, Sf.bulkMapD hI k p₀ = x := by
  exact ars_near_lift hI Sf R₁ hR₁ t ht htN k x hx

/-- **NS6.** Every point of the lower bulk is in the bulk: `r ≥ ρ > L_T/32 > R` (`16R < L_T`).

Hypothesis `h32` is needed: `16 R < L_T` gives only `L_T/32 > R/2`; the lemma needs `32 R ≤ L_T`, which is not a
consequence of `FamilyScales` or of `Params` (it is a tail condition: `R/L_T = 5R₁/(2π u³²)`, `u = hiRX`). Without it a
point with `L_T/32 < r ≤ R` lies in `RegBulkLow` and not in the image of `bulkMap` (`bulkMap_radius`: image has `r_M > R`).
The statement with `h32` is `ars_lo_lift` (extra hypothesis `32 * R ≤ L_T` at member `k`) and the tail lemma `ars_R32`
(`∃ N₁, ∀ Sf, N₁ ≤ Sf.N₀ → ∀ k, 32 * (Is (k + Sf.N₀)).P.R ≤ (Is (k + Sf.N₀)).P.LT`), both in `AtlasModelsArrScalesAux3.lean`. -/
theorem lo_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (t : ℝ)
    (h32 : 32 * (Is (k + Sf.N₀)).P.R ≤ (Is (k + Sf.N₀)).P.LT) (x : (Sf.datum hI k).M)
    (hx : RegBulkLow hI Sf k t x) : ∃ p₀ : BulkCover (Is (k + Sf.N₀)).D, Sf.bulkMapD hI k p₀ = x := by
  exact ars_lo_lift hI Sf k t h32 x hx

/-- **NS7.** Hypotheses of the COARSE array model in M2: for `t < nearT0`, a point of `RegNear` with a frame,
and `modelRlo ≤ R ≤ hiRX`: `ArrHyp` at size `Rm = min R (S t)` (`2 ≤ Rm`; margin `50 R₁g_s S(t) ≤ g_s/t < s`); far arrays `8(hiRX + 2) L_T/32 ≤ L_b`, tail), and `0 ≤ arrErr3 ≤ hiErr + 8t^{1/4}`
(`g_s Rm³/s < t S(t)³ = 8t^{1/4}` as `g_s < t s`), `arrN₀ ≤ 2(⌈1/32⌉ + 1)` (`arrN₀_le`, `s ≤ L_T/32`). -/
theorem near_arrHyp (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ (AH : AtiyahHitchinData) (R₁ : ℝ),
      (∀ N, (Is N).P.R = R₁ * (Is N).P.gs) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, t < nearT0 R₁ → ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
        RegNear hI Sf k t (Sf.bulkMapD hI k p₀) →
        ∀ fr : ArrFrame, ArrFrameAt (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) fr →
        ∀ R, modelRlo AH ≤ R → R ≤ hiRX Sf k →
          ArrHyp hI Sf k p₀ fr (min R (modelS t)) ∧ 0 ≤ arrErr3 hI Sf k p₀ (min R (modelS t)) ∧
            arrErr3 hI Sf k p₀ (min R (modelS t)) ≤ hiErr Sf k + 8 * t ^ (1 / 4 : ℝ) ∧
            arrN₀ (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ≤ 2 * (⌈(1 / 32 : ℝ)⌉₊ + 1) := by
  exact ars_near_arrHyp hI

/-- **NS8.** Hypotheses of the GOOD array model in M3 regime (a): a point of `RegBulkLow` with
`s ≤ loB(t) L_T`, a frame, `modelRlo ≤ R ≤ hiRX`: `ArrHyp` at size `R` (margin `50 R₁g_s hiRX ≤ L_T/32 < s`, far arrays
`8(hiRX + 2)√(L_T L_b) ≤ L_b`: tails), `0 ≤ arrErr3 ≤ 2 hiErr` (`g_s R³/s ≤ 32 g_s hiRX³/L_T ≤ hiErr`, tail: in the
`u = hiRX` form `g_s u⁷ ≤ L_T/32`), and `arrN₀ ≤ 2(⌈loB t⌉ + 1)` (`arrN₀_le`). `arrErr3` (`R³`) in place of `arrErr` (`R`). -/
theorem lo_arrHyp (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ AH : AtiyahHitchinData,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
        RegBulkLow hI Sf k t (Sf.bulkMapD hI k p₀) →
        (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) ≤ loB t * (Sf.datum hI k).LT →
        ∀ fr : ArrFrame, ArrFrameAt (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) fr →
        ∀ R, modelRlo AH ≤ R → R ≤ hiRX Sf k →
          ArrHyp hI Sf k p₀ fr R ∧ 0 ≤ arrErr3 hI Sf k p₀ R ∧ arrErr3 hI Sf k p₀ R ≤ 2 * hiErr Sf k ∧
            arrN₀ (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ≤ 2 * (⌈loB t⌉₊ + 1) := by
  exact ars_lo_arrHyp hI

/-- **NS9.** M3 regime (c) satisfies the generalised M4 hypothesis with `τ = hiErr`: `s > loB(t) L_T`
and `s ≥ hiC1(t) L_b` give `L_T/s ≤ min(√t/8, (4 hiW t + 1) L_T/L_b) ≤ 0.5 (L_T/L_b)^{1/4}` (balance at
`t^{3/4} ≍ L_T/L_b`); `hiErr ≤ 1/8`, `4 hiErr hiRX = 4(L_T/L_b)^{3/16} ≤ 1` (tail). -/
theorem loC_hiGen (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      loB t * (Sf.datum hI k).LT < (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) →
      hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P →
      ∀ R, R ≤ hiRX Sf k → HiGen hI Sf k p₀ (hiErr Sf k) R := by
  exact ars_loC_hiGen hI

/-- **NS10.** M3 regime (b) satisfies the generalised M4 hypothesis with `τ = 1/loB t = √t/8` at the coarse size
`min R (S t)`: `L_T ≤ τ s` is `loB(t) L_T ≤ s`; `τ ≤ 1/8` for `t ≤ 1`; `4τ S(t) = t^{1/4} ≤ 1` (third clause of `HiGen` is `4τRm ≤ 1`). -/
theorem loB_hiGen (hI : FamilyScales Is) (Sf : SolFamily Is) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ)
    (p₀ : BulkCover (Is (k + Sf.N₀)).D) (h : loB t * (Sf.datum hI k).LT < (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))
    (R : ℝ) : HiGen hI Sf k p₀ (loB t)⁻¹ (min R (modelS t)) ∧ 0 < (loB t)⁻¹ := by
  exact ars_loB_hiGen hI Sf t ht k p₀ h R

/-- **NS12.** `|1/loB t| = √t/8 → 0` as `t → 0⁺`. -/
theorem loB_inv_tendsto : Tendsto (fun t : ℝ => |(loB t)⁻¹|) (𝓝[>] 0) (𝓝 0) := by
  exact ars_loB_inv_tendsto

/-- **NS11 (bridge to M4).** The upper bulk satisfies the generalised hypothesis with `τ = hiErr² =
(L_T/L_b)^{1/2}` (`s > √(L_T L_b)`; `τ ≤ 1/8` and `4τ hiRX = 4(L_T/L_b)^{7/16} ≤ 1`: tail), and `hiErr² ≤ hiErr`. With it
every M4 clause lemma is the corollary of its generalised version in `AtlasModelsBulkLowGen*.lean` (error
`C(hiErr + hiErr²) ≤ 2C hiErr`). -/
theorem hiGen_of_high (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      hiErr Sf k ^ 2 ≤ hiErr Sf k ∧ ∀ R, R ≤ hiRX Sf k → HiGen hI Sf k p₀ (hiErr Sf k ^ 2) R := by
  exact ars_hiGen_of_high hI

end Approx
end EinsteinSmallDiameter
