import EinsteinSmallDiameter.Approx.ShellReduceDefs
import EinsteinSmallDiameter.Approx.PointRef
import EinsteinSmallDiameter.Approx.PointRefCharts
import EinsteinSmallDiameter.Approx.Phi1RefReading
import EinsteinSmallDiameter.Approx.ACoreRefReading5

/-!
# Lemmas `(C)`: reading bounds of the three shell forms in the reference charts 

Reduction of `phi1_pointRef`, `aCore_pointRef`, `matching_pointRef` to `RefReading` bounds in the reference
charts `refChart'` (`PointRefCharts.lean`): `pointRef_of_refReading` (generic, from `pointRef_of_chart_ext`
and `refChart'_props`), then per lemma a lemma `*_refReading` (piece (C)) and the reduction
`*_pointRef_of_leaf` (same statement as the `ShellReduce.lean` lemma).

Shape of a piece (C): there are universal constants (`C`, `A₀`: independent of `N`, of the admissible chart
`Φ` and of `A`) and extensions `φh, omh` to `ℝ³ × Y` (the reference chart lemmas `CoreCover` near the cut-off
`g_s r_Y = r₁`) of `phiProd` and of the form to be read, such that for EVERY centre `q ∈ CoreCover` of the region
and every scale `0 < s ≤ max(g_s, g_s r_Y(q))`, the pair `(φh, omh)` has `RefReading` bounds
(`C³`, positive, metric `≥ A₀⁻¹` for the 3-form; `C³` with bound `e` for `omh`) in the explicit chart
`refChart' P AH q s` (formula in `PointRefCharts.lean`).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Generic reduction (A)+(B).** -/
theorem pointRef_of_refReading (I : ConstructionInput) {lo hi : ℝ} {k : ℕ}
    (φh : TauCeti.RoughForm 𝓘₇ (E3 × I.AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × I.AH.Y) ℝ k)
    (φr : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3)
    (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k)
    (hφ : ∀ q : CoreCover I.P I.AH, φr q = φh q.1) (ho : ∀ q : CoreCover I.P I.AH, om q = omh q.1)
    (Φ : E7 → CoreCover I.P I.AH) (s A A₀ e : ℝ) (j : ℕ) (hadm : CoreAdm I lo hi Φ s A)
    (hread : ∀ q : CoreCover I.P I.AH, lo ≤ I.P.gs * I.AH.r q.1.2 → I.P.gs * I.AH.r q.1.2 ≤ hi →
      s ≤ max I.P.gs (I.P.gs * I.AH.r q.1.2) →
      RefReading φh omh (refChart' I.P I.AH q.1 s) s A₀ e j) :
    PointRef φr om Φ s A₀ e j := by
  obtain ⟨hs, hΦ, hr, -, -, -⟩ := hadm
  refine pointRef_of_chart_ext (coreCoverOpens I.P I.AH) φh omh φr om hφ ho Φ s A₀ e j hΦ ?_
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hr p hp
  obtain ⟨hz, hsm, hinv⟩ := refChart'_props I.P I.AH (Φ p).1 hs h3
  exact ⟨refChart' I.P I.AH (Φ p).1 s, hsm, hz, hinv, hread (Φ p) h1 h2 h3⟩

/-- **Lemma (C-phi1) (the core-structure lemma with derivatives).** Reference readings of `φ_prod` and `m̃φ₁` on the
region `{g_s r_Y ≤ 2r_c}`, bound `Cε`.
Proof plan. *End* (`r_Y > 2R₁`): in `refChart'` the reading of `φ_prod` is `s⁻³·` the pull-back by
`v ↦ (nMul n₀ (sΛ⁻¹t), endMap(z₀ + δ w4C w))`; `λⁱ` read as `s·(const + O(s/L_T))` (`s ≤ L_T/4`), `g_s²Wᵢ` as
`g_s²δ²·(Wᵢ^TN + O(e^{−c|z|²}))` (`triple_close`, `metric_close`, `δ = s/(4g_s|z₀|)`, so `g_s²δ²|z|² ≈ s²/16`): a
`C³`-small perturbation of the explicit reading of `endPhiTN` (`EndModel.lean`), positive with metric `≍ 1`.
`m̃φ₁`: `φ₁ = −2λ³¹∧g_s²μ₂ − 2λ¹²∧g_s²μ₃ + g_s⁴Ψ` (`phi1Of`) with `μᵢ`, `Ψ` built from the Killing fields `ξ_j`; the
needed bounds `|∂^j φ₁| ≲ (g_s + r)ρ^{−j}` (`j ≤ 3`, `ρ = max(g_s, r)`) require **derivative bounds of the `ξ_j` on the
end (`∇²ξ = Rm·ξ`, `Rm` from `metric_close`; `r^j|∇^jξ| ≤ Cr`)**, then `m̃(g_s + r) ≤ 3m̃r_c = (3π/40)ε`. *Compact part* (`r_Y ≤ 2R₁`): `φ_prod` reads as a fixed smooth
family (finite atlas `CptData`, compact parameter set), `φ₁` smooth (`phi1Of_smooth`), `|φ₁| ≤ C(g_s + r)` and
`m̃ ≤ Cε`. Extensions `φh, omh`: the same formulas with `q.1.1`, `q.1.2` on `ℝ³ × Y` (`mpullback` of the
projections; `phi1Of` is built from forms on `Y`). -/
theorem phi1_refReading {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C A₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ,
      ∃ (φh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3),
        (∀ q : CoreCover (Is N).P (Is N).AH, φh q.1 = phiProd (Is N).P (Is N).AH q) ∧
        (∀ q : CoreCover (Is N).P (Is N).AH, omh q.1 =
          (Scales.mt (Is N).P • atPoint (phi1 (Is N).AH (Is N).P) q : Alt 3)) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefReading φh omh (refChart' (Is N).P (Is N).AH q.1 s) s A₀ (C * Scales.ε (Is N).P) 3 :=
  phi1_refReading_main hI hY

/-- **`phi1_pointRef`, reduced to (C-phi1)** (same statement as the lemma in `ShellReduce.lean`). -/
theorem phi1_pointRef_of_leaf {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C : ℝ) (A₀ : ℝ → ℝ), 0 ≤ C ∧ ∀ N (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdm (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A →
      PointRef (phiProd (Is N).P (Is N).AH)
        (fun q ↦ (Scales.mt (Is N).P • atPoint (phi1 (Is N).AH (Is N).P) q : Alt 3)) Φ s (A₀ A)
        (C * Scales.ε (Is N).P) 3 := by
  obtain ⟨C, A₀', hC, h⟩ := phi1_refReading hI hY
  refine ⟨C, fun _ ↦ A₀', hC, fun N Φ s A hadm ↦ ?_⟩
  obtain ⟨φh, omh, h1, h2, h3⟩ := h N
  exact pointRef_of_refReading (Is N) φh omh _ _ (fun q ↦ (h1 q).symm) (fun q ↦ (h2 q).symm) Φ s A _ _ 3
    hadm (fun q _ hhi hs' ↦ h3 q s hadm.1 hhi hs')

/-- **Lemma (C-aCore) (the potentials lemma, (iii), along the plane).** Reference readings of
`a_Fλ¹²³` on the region `{g_s r_Y ≤ 2r_c}`, bound `Cε log(1/ε)`.
Proof plan. `a_F = aCore (Is N) F` depends on `n = q.1.1` only (extension: the same function of `n`, and `λⁱ`
through the projection to `ℝ³`); `|a_F| ≤ Cε log(1/ε)` (`cF_near_one` at the base plane, at distance `≥ L_T/4` from
the planes of the other families) and `|∂^j_λ a_F| ≤ CεL_T^{−j}` (`bt_cF_bound`-type bounds for the potentials
of the other families, `aCore_smooth`; the left-invariant fields `∂₃ + n²∂₁` have a growing coefficient, so the
`n`-derivative bounds must come from the periodicity / invariance of `c_F`, not from coordinate bounds alone);
in `refChart'` the `ℝ³`-part is `n₀·(sΛ⁻¹t)` (left translation, so `a_F(n₀·u)` with `|u| ≲ s/L_T`), hence
`s^j|∂^j a_F| ≤ C ε (s/L_T)^j ≤ Cε`; `λ¹²³ = L_TL₂L₃dn¹²³` reads as `s³` times a constant plus `O(s)` form. -/
theorem aCore_refReading {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C A₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (F : Fam),
      ∃ (φh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3),
        (∀ q : CoreCover (Is N).P (Is N).AH, φh q.1 = phiProd (Is N).P (Is N).AH q) ∧
        (∀ q : CoreCover (Is N).P (Is N).AH, omh q.1 =
          (aCore (Is N) F q • w12 (lam (Is N).P (Is N).AH 0 q)
            (w11 (lam (Is N).P (Is N).AH 1 q) (lam (Is N).P (Is N).AH 2 q)) : Alt 3)) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefReading φh omh (refChart' (Is N).P (Is N).AH q.1 s) s A₀
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 := by
  -- `ACoreRefReading5.lean` (frame bounds in `ACoreRefReading1-4`).
  exact aCore_refReading_proof hI hY

/-- **`aCore_pointRef`, reduced to (C-aCore)** (same statement as the lemma in `ShellReduce.lean`). -/
theorem aCore_pointRef_of_leaf {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C : ℝ) (A₀ : ℝ → ℝ), 0 ≤ C ∧ ∀ N (F : Fam) (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdm (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A →
      PointRef (phiProd (Is N).P (Is N).AH)
        (fun q ↦ (aCore (Is N) F q • w12 (lam (Is N).P (Is N).AH 0 q)
          (w11 (lam (Is N).P (Is N).AH 1 q) (lam (Is N).P (Is N).AH 2 q)) : Alt 3)) Φ s (A₀ A)
        (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 := by
  obtain ⟨C, A₀', hC, h⟩ := aCore_refReading hI hY
  refine ⟨C, fun _ ↦ A₀', hC, fun N F Φ s A hadm ↦ ?_⟩
  obtain ⟨φh, omh, h1, h2, h3⟩ := h N F
  exact pointRef_of_refReading (Is N) φh omh _ _ (fun q ↦ (h1 q).symm) (fun q ↦ (h2 q).symm) Φ s A _ _ 3
    hadm (fun q _ hhi hs' ↦ h3 q s hadm.1 hhi hs')

/-- **Lemma (C-matching) (the matching lemma, `Y`-side).** For `N ≥ N₀`, on the shell `[r_c/2, 2r_c]`,
reference readings of `φ_prod − φ_prod^TN = Σλⁱ∧g_s²(Wᵢ − Wᵢ^TN)` with bound `|τ₀|r_cε`.
Proof plan. There `r_Y ≥ r_c/(2g_s) = 1/(20ε) > 2R₁`: end charts only. `φ_prod` as in (C-phi1) (`A₀` universal);
`triple_close` (with `IsTNTriple`: `WT i` is `Wᵢ^TN` in `z`) gives `|∂^k(Wᵢ − Wᵢ^TN)| ≤ C_k e^{−c|z|²}` in `z`;
in `refChart'` the reading of `λⁱ∧g_s²(Wᵢ − Wᵢ^TN)` is `s³·O(e^{−c|z|²}(δ|z|)^{...})`, i.e. `≲ poly(1/ε) e^{−c/(20ε)}
≤ (π/20)ε² = |τ₀|r_cε` for `N ≥ N₀`. Extensions: `φh` as in (C-phi1),
`omh := φh − (phiProdTN extended)`, with `WT` extended to the form `WT i ∘ snd` on `ℝ³ × Y`. -/
theorem matching_refReading {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (N₀ A₀ : ℝ), ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∃ (φh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3),
        (∀ q : CoreCover (Is N).P (Is N).AH, φh q.1 = phiProd (Is N).P (Is N).AH q) ∧
        (∀ q : CoreCover (Is N).P (Is N).AH, omh q.1 =
          (atPoint (phiProd (Is N).P (Is N).AH) q - atPoint (phiProdTN (Is N).P (Is N).AH WT) q : Alt 3)) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefReading φh omh (refChart' (Is N).P (Is N).AH q.1 s) s A₀
            (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) 3 :=
  matching_refReading_proof hI hY

/-- **`matching_pointRef`, reduced to (C-matching)** (same statement as the lemma in `ShellReduce.lean`). -/
theorem matching_pointRef_of_leaf {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (N₀ : ℝ) (A₀ : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdm (Is N) (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P) Φ s A →
      PointRef (phiProd (Is N).P (Is N).AH)
        (fun q ↦ (atPoint (phiProd (Is N).P (Is N).AH) q - atPoint (phiProdTN (Is N).P (Is N).AH WT) q : Alt 3))
        Φ s (A₀ A) (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) 3 := by
  obtain ⟨N₀, A₀', h⟩ := matching_refReading hI hY
  refine ⟨N₀, fun _ ↦ A₀', fun N hN WT hWT Φ s A hadm ↦ ?_⟩
  obtain ⟨φh, omh, h1, h2, h3⟩ := h N hN WT hWT
  exact pointRef_of_refReading (Is N) φh omh _ _ (fun q ↦ (h1 q).symm) (fun q ↦ (h2 q).symm) Φ s A _ _ 3
    hadm (fun q hlo hhi hs' ↦ h3 q s hadm.1 hlo hhi hs')


end Approx
end EinsteinSmallDiameter
