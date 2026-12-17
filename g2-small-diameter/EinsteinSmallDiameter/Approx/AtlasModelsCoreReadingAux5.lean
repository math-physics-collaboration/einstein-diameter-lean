import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW2c

/-!
# AtlasModelsCoreReadingAux5: `φ_prod` in the model chart

The lemma `coRA_prod_reading`: the scaled reading of `φ_prod` in the honest model chart is
`coreReading` plus the explicit group-law term, which is `O(ε (R + 1))` in `C^{1,α}(B(0,1/2))`.

Helper: `lamSh`,
`reading_lam_shift` — the reading of `λʲ` in a chart with base point shifted along `n²`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA5

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 CoreReadingA2

variable {Is : ℕ → ConstructionInput}

/-- `s⁻¹ λʲ` in a chart with shifted base point. -/
noncomputable def lamSh (c e : ℝ) (j : Fin 3) (p : E7) : Alt 1 :=
  match j with
  | 0 => tfm 1 + (-(c * E7.coord 2 p + e)) • tfm 3
  | 1 => tfm 2
  | 2 => tfm 3

theorem lamSh_apply (c e : ℝ) (p : E7) (v : Fin 1 → E7) :
    lamSh c e 0 p v = E7.coord 1 (v 0) + (-(c * E7.coord 2 p + e)) * E7.coord 3 (v 0) ∧
    lamSh c e 1 p v = E7.coord 2 (v 0) ∧ lamSh c e 2 p v = E7.coord 3 (v 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lamSh, tfm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rfl
  · rfl
  · rfl

/-- The reading of `λʲ` in the chart `v ↦ a' + chartT P n s v` with `a' 1 = n 1 + e1`: `s • lamSh c (L_T e1/L₃) j`. -/
theorem reading_lam_shift (P : Params) (n a' : E3) (e1 : ℝ) (ha : a' 1 = n 1 + e1) (s : ℝ) (p : E7) (j : Fin 3) :
    (lamN P j (a' + chartT P n s p)).compContinuousLinearMap (chartT P n s) =
      s • lamSh (s * P.LT / (P.L2 * P.L3)) (P.LT * e1 / P.L3) j p := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  ext v
  show (lamN P j (a' + chartT P n s p)) (fun i => chartT P n s (v i)) = s * (lamSh _ _ j p) v
  obtain ⟨c0, c1, c2⟩ := chartT_coords P n s (v 0)
  obtain ⟨d0, d1, d2⟩ := chartT_coords P n s p
  obtain ⟨l0, l1, l2⟩ := lamN_apply P (a' + chartT P n s p) (fun i => chartT P n s (v i))
  obtain ⟨m0, m1, m2⟩ := lamSh_apply (s * P.LT / (P.L2 * P.L3)) (P.LT * e1 / P.L3) p v
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [l0, m0]
    simp only [PiLp.add_apply, c0, c2, d1, ha]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [l1, m1]
    simp only [c1]
    field_simp
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [l2, m2]
    simp only [c2]
    field_simp

/-- **CR-5 (`φ_prod` in the honest model chart).** With `N = k + N₀`, `s = ρ(x) ≥ g_s`, `κ = g_s/s`, `1 ≤ κR`,
`‖t₀‖ ≤ R`, `r_Y(y) ≤ R`, `g_s(R + 1) < r_c, r₁` (so the chart is not junk), the difference
`f(p) = s⁻³ (coRA_chart … )^* φ_prod (p) − coreReading (coMH …) y p` is `C¹` on `B(0,1/2)` and
`‖f‖_{C^{1,α₀}(B(0,1/2))} ≤ Cg ε (R + 1)` (`ε = Scales.ε = g_s/L_T`), `Cg` depending on `Cy` only.

Proof plan.
1. The `E3`-part of the chart is `a' + chartT P n s p` with `n = q.1.1`, `a' = n + nMulL n (nScale s t₀)` (`nMul_eq_add`,
   linearity of `nScale`, `chartT = nMulL n ∘ lamScale s ∘ tProj`), and `a' 1 = n 1 + s t₀₁/L₂`: `reading_lam_shift` gives
   `s⁻¹ Φ^*λʲ = lamSh c e j` with `c = s L_T/(L₂L₃)`, `e = c t₀₁` (`t₀₁ = t₀ 1`, the coordinate). The `Y`-part: `reading_YFX_gen`
   (`AtlasCptAux15`) with `g = ycast ∘ chartY y`, `σ = 0`, `τ = 1` (`affF`), `Wc = g_s² W`; then, as in `reading_phiProdX_gen`,
   `s⁻³Φ^*φ_prod = lamSh₀∧lamSh₁∧lamSh₂ + κ² Σ lamShⱼ ∧ Ŵⱼ` (`Ŵⱼ = ycg … (W j)`); `toCoreCover` is not junk (`r_Y` moves `≤ 1`).
   `reading_val_phiProd` passes from `CoreCover` to `E3 × Y`.
2. `lamSh₀∧lamSh₁∧lamSh₂ = dt¹²³` (the `dt³`-term dies), `lamSh₁ = dt²`, `lamSh₂ = dt³`, so
   `f(p) = −κ² (c E7.coord 2 p + e) • (dt³ ∧ Ŵ₀(p))` EXACTLY, and `Ŵ₀(p)` matches the `W₀`-term of `coreReading` (`coMH` has
   `κ = coK` by `coreMdl_κ`, `0 < κ ≤ 1` since `s ≥ g_s`; `ycast`: `subst` through `hY`).
3. Size: `κ² c = g_s² L_T/(s L₂ L₃) ≤ ε/16` (`s ≥ g_s`, `L₂L₃ ≥ 16L_T²` from `Params.L2_ge/L3_ge`), `|c p₂ + e| ≤ c(R + 1/2)`
   on `B(0,1/2)`, the coefficient is affine in `p` (derivative `c e₂`, second derivative `0`); `Ŵ₀ = ` reading of `W₀` in
   `chartY y` composed with `wProj`: jets `≤ C(Cy)` on `B(0,1)` from `GoodChartY` (last clause; the reading through
   `basisE4` coefficients as in `jb_ycg_W`). Leibniz (`norm_iteratedFDeriv_mul_le`-type, or `jbComp'`) gives jets of order
   `≤ 2` of `f` bounded by `C(Cy) ε (R + 1)`; then `CoreReadingA1.coRA_holder_of_C2` (needs `ContDiff ℝ 2` on a neighbourhood;
   if only `ContDiffOn` on the ball is available, re-prove `coRA_holder_of_C2` with `ContDiffOn` on the open ball). -/
theorem coRA_prod_reading (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (Cy : ℝ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (Sf : SolFamily Is) (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
      (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Is (k + Sf.N₀)).P.gs ≤ (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) →
      ∀ R, 1 ≤ coK hI Sf k F q * R →
      (Is (k + Sf.N₀)).P.gs * (R + 1) < Scales.rc (Is (k + Sf.N₀)).P →
      (Is (k + Sf.N₀)).P.gs * (R + 1) < (Is (k + Sf.N₀)).P.r1 →
      ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
        ContDiffOn ℝ 1 (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
            chartReading (coRA_chart (Is (k + Sf.N₀)) q q.1.1 ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q)) t₀
              (fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w))) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p -
            coreReading (coMH hI Sf Yc k F q chartY hc) y p) (ball 0 (1 / 2)) ∧
        holderENormOn 1 α₀ (ball 0 (1 / 2)) (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 •
            chartReading (coRA_chart (Is (k + Sf.N₀)) q q.1.1 ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q)) t₀
              (fun w ↦ ycast (hY (k + Sf.N₀)).symm (chartY y w))) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p -
            coreReading (coMH hI Sf Yc k F q chartY hc) y p) ≤
          ENNReal.ofReal (Cg * (Scales.ε (Is (k + Sf.N₀)).P * (R + 1))) := by
  exact CoreReadingW2.coRA_prod_reading_W2 hI Yc hY Cy

end CoreReadingA5
end Approx
end EinsteinSmallDiameter
