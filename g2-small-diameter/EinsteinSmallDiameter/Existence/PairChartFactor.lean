import EinsteinSmallDiameter.Existence.PairChartNatural
import EinsteinSmallDiameter.Existence.PairChartFactorAux3
import EinsteinSmallDiameter.Existence.PairChartFactorAux7

/-!
# Pair chart layer, part B: the symbol of `𝔻̂` at `φ₀` and its Dirac factor at every positive form

Analogue of `ChartSystemFactor.lean`
(`𝒟_𝖳`, 63 × 35 tables) for the 8 × 8 system of `𝔻̂`; the table `dhatSymbol` and its left factor
`dhatFactor` with `KᵢAⱼ + KⱼAᵢ = 2δᵢⱼ` are in `DiracFactor.lean`.

`pcs_bridge` is stated UP TO BLOCK SCALINGS `a` (rows of `𝔻`), `b` (row of `d*`), `c` (column of
the function): the table `dhatSymbol` was computed from the mathematical definition, not from Lean's normalisations of `wedge`, `interior`, `topRatio`,
`codiff1`; each of the three non-zero blocks of the symbol is a `G₂`-invariant tensor (`φ₀(a,j,b)`,
`δₐⱼ`, `δⱼ_b`; the invariant trilinear forms on `ℝ⁷` are the multiples of `φ₀`), so any change of
normalisation multiplies a whole block by a non-zero constant, which `a, b, c` absorb. The factor
is then `diag(1,…,1,c)⁻¹ · dhatFactor · diag(a,…,a,b)⁻¹` (transported by frames).

Main statements: `pcs_bridge`, `pcs_factor`, `pair_symbol_system`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V8" => EuclideanSpace ℝ (Fin 8)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-- **Lemma (the symbol of `𝔻̂` at `φ₀`, up to block scalings).** There
are non-zero `a, b, c` with `pcCoord (symDH φ₀ j x)_m = s_m ∑ₙ dhatSymbol j m n · t_n · pcCoord(x)_n`,
`s = (a,…,a,b)`, `t = (1,…,1,c)`.
Proof: finite coordinate check, technique of `SymbolBridge.lean` / `sb_bridge` (bases `e_i`,
`sum7`, integer tables `phiC`, `psiC` of `G2/StandardCoeff.lean`, conventions proved in
`SymbolBridgeAux3.lean`: `sb_starφ`, `sb_curry_phi`, standard `extDeriv` coefficients). At the constant
`φ₀` with the linear forms `p ↦ pⱼx`: `mextDeriv` gives `eʲ ∧ (ι_{v♯}ψ₀ + f() φ₀)` (`symGw stdPhi = 1`:
the frame of `φ₀` is in the stabiliser, an isometry), so row `m < 7` is
`topRatio φ₀ ((ι_{e_m}ψ₀) ∧ eʲ ∧ ι_{v♯}ψ₀) + f()·topRatio φ₀ ((ι_{e_m}ψ₀) ∧ eʲ ∧ φ₀)`, i.e.
`a·(2 φ₀(m,j,b) vᵇ − 4c δₘⱼ f())`, and row `7` is `−∗₀(eʲ ∧ ∗₀ v) = b·(−vⱼ)`. Find `a, b, c` from three
entries, then check all `7 · 8 · 8` entries (one lemma per `j`, `decide`-free: `simp` with the tables
and `norm_num`). Truth: block structure forced by `G₂`-invariance (module docstring); non-vanishing of
the blocks: `(ι_Zψ)∧φ = 4∗Z♭` and `(ι_Zψ)∧ξ∧(ι_Vψ) = 2φ(Z,ξ,V)·vol`-type identities, which hold with non-zero constants in any normalisation. -/
theorem pcs_bridge : ∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
    ∀ (j : Fin 7) (x : Alt 1 × Alt 0) (m : Fin 8),
      pcCoord (symDH stdPhi j x) m = (if m.val < 7 then a else b) *
        ∑ n, (dhatSymbol j m n : ℝ) * ((if n.val < 7 then 1 else c) * pcCoord x n) :=
  ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun j x m => pb_bridge j x m⟩

/-- **Lemma (Dirac factor of `𝔻̂` at every positive form).** For any
representation `symA` of `symDH` in the coordinates `pcCoord` (e.g. the one of `pcs_symbols`), there
are smooth `symK`, `symG` with `KᵢAⱼ + KⱼAᵢ = 2Gᵢⱼ Id`, `G` symmetric, and uniform bounds on every
admissible set `{C⁻¹ ≤ g_w ≤ C}`.
Proof: copy of `ChartSystemFactor.lean` with 8 × 8 tables: `symG := symGw`
(`symGw_props`); `symK w j := ` transport by the frame `F = frame w` of
`K₀ = diag(1,…,1,c)⁻¹ · dhatFactor · diag(a,…,a,b)⁻¹` (constants of `pcs_bridge`), as `symKw`;
frame independence (`K₀` is invariant under the stabiliser of `φ₀`: `dhatFactor` is built from
`φ₀(·,j,·)` and `δ`, the stabiliser is a group of isometries fixing `φ₀`, `csym_stab_isom`) and
`csym_smooth_of_frame` give smoothness; the identity is the transport (`pcs_pullAlt` at `A = F`,
`w = F^*φ₀`, and `pcs_bridge`) of `dhat_dirac_factor` (`DiracFactor.lean`), as `symKw_factor`;
bounds: `fac_bounds`-type estimates of `‖F‖, ‖F⁻¹‖` from the metric bounds. -/
theorem pcs_factor (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
    (hA : ∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x)) :
    ∃ (symK : Alt 3 → Fin 7 → (V8 →L[ℝ] V8)) (symG : Alt 3 → Matrix (Fin 7) (Fin 7) ℝ),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symK w j) {w | IsPositive w}) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun w => symG w i j) {w | IsPositive w}) ∧
      (∀ w, IsPositive w → ∀ i j, (symK w i).comp (symA w j) + (symK w j).comp (symA w i) =
        (2 * symG w i j) • ContinuousLinearMap.id ℝ V8) ∧
      (∀ w, IsPositive w → ∀ i j, symG w i j = symG w j i) ∧
      (∀ C : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∀ w : Alt 3, IsPositive w →
        (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
        (∀ j, ‖symA w j‖ ≤ Λ ∧ ‖symK w j‖ ≤ Λ) ∧
        ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symG w i j * ξ i * ξ j ∧
          ∑ i, ∑ j, symG w i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) := by
  obtain ⟨hGs, hGsym, hGb⟩ := symGw_props
  refine ⟨fun w j => pbMat (kEnt w (symGw w) j), symGw, pb_symK_smooth, hGs,
    pb_factor_identity symA hA, hGsym, ?_⟩
  intro C
  obtain ⟨ΛG, hΛG, hG⟩ := hGb C
  have hK := isCompact_admissible C
  have hsub : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} ⊆ {w | IsPositive w} :=
    fun w hw => hw.1
  have hcont : ContinuousOn (fun w : Alt 3 => ∑ j : Fin 7,
      (‖symA w j‖ + ‖pbMat (kEnt w (symGw w) j)‖))
      {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
        C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact ((pb_symA_smooth symA hA j).continuousOn.mono hsub).norm.add
      ((pb_symK_smooth j).continuousOn.mono hsub).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max ΛG (|M| + 1), lt_max_of_lt_left hΛG, fun w hw hm => ?_⟩
  have hmem : w ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} := ⟨hw, hm⟩
  have hMw := hM w hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
    add_nonneg (norm_nonneg _) (norm_nonneg _))] at hMw
  refine ⟨fun j => ?_, fun ξ => ?_⟩
  · have hj : ‖symA w j‖ + ‖pbMat (kEnt w (symGw w) j)‖ ≤
        ∑ j : Fin 7, (‖symA w j‖ + ‖pbMat (kEnt w (symGw w) j)‖) :=
      Finset.single_le_sum (f := fun j => ‖symA w j‖ + ‖pbMat (kEnt w (symGw w) j)‖)
        (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
    have h1 : M ≤ |M| := le_abs_self M
    have h2 : |M| + 1 ≤ max ΛG (|M| + 1) := le_max_right _ _
    constructor <;> nlinarith [norm_nonneg (symA w j), norm_nonneg (pbMat (kEnt w (symGw w) j))]
  · obtain ⟨h1, h2⟩ := hG w hw hm ξ
    have hΛ : ΛG ≤ max ΛG (|M| + 1) := le_max_left _ _
    have hpos : 0 < ΛG := hΛG
    have hs : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
    · gcongr
    · exact mul_le_mul_of_nonneg_right hΛ hs

/-- **Lemma (the pair symbol system; analogue of `chart_symbol_system`).**
Same shape as `chart_symbol_system` with `cf = cg = pcCoord`, `ℝ⁸` on both sides and the operator
`dhatComp`. Proof: `pcs_symbols` (gives `symA`, `symB`), `pcs_factor symA` (gives `symK`, `symG`),
and `pcs_jet` mapped by `pcCoord` (additive, `map_sum`); the derivative of
`q ↦ pcCoord (v q, f q)` in direction `eⱼ` is `pcCoord (∂ⱼv, ∂ⱼf)` (`ContinuousLinearEquiv.comp_fderiv`,
`DifferentiableAt.prodMk`; `v, f` are differentiable at `p ∈ U`, `U` open). -/
theorem pair_symbol_system :
    ∃ (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8)) (symK : Alt 3 → Fin 7 → (V8 →L[ℝ] V8))
      (symG : Alt 3 → Matrix (Fin 7) (Fin 7) ℝ)
      (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8)),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w}) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun w => symK w j) {w | IsPositive w}) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun w => symG w i j) {w | IsPositive w}) ∧
      ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2)
        ({w | IsPositive w} ×ˢ univ) ∧
      (∀ w, IsPositive w → ∀ i j, (symK w i).comp (symA w j) + (symK w j).comp (symA w i) =
        (2 * symG w i j) • ContinuousLinearMap.id ℝ V8) ∧
      (∀ w, IsPositive w → ∀ i j, symG w i j = symG w j i) ∧
      (∀ C : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∀ w : Alt 3, IsPositive w →
        (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
        (∀ j, ‖symA w j‖ ≤ Λ ∧ ‖symK w j‖ ≤ Λ) ∧
        ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symG w i j * ξ i * ξ j ∧
          ∑ i, ∑ j, symG w i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
      ∀ (U : Set E7) (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
        (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0), IsOpen U →
        ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) U →
        (∀ p ∈ U, IsPositive (atPoint (k := 3) bg p)) →
        ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) v p) U →
        ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) f p) U → ∀ p ∈ U,
          pcCoord (dhatComp bg v f p) =
            ∑ j, symA (atPoint (k := 3) bg p) j
                (pd (fun q : R7 => pcCoord (atPoint (k := 1) v (show E7 from q),
                  atPoint (k := 0) f (show E7 from q))) j p) +
              symB (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
                (pcCoord (atPoint (k := 1) v p, atPoint (k := 0) f p)) := by
  obtain ⟨symA, symB, hA, hB, hAs, hBs⟩ := pcs_symbols
  obtain ⟨symK, symG, hKs, hGs, hid, hsym, hb⟩ := pcs_factor symA hA
  refine ⟨symA, symK, symG, symB, hAs, hKs, hGs, hBs, hid, hsym, hb, ?_⟩
  intro U bg v f hU hbg hpos hv hf p hp
  have hjet := pcs_jet hU bg v f hbg hpos hv hf hp
  have hvd : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 1) v q) p :=
    (hv.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
  have hfd : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 0) f q) p :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
  have hw := hpos p hp
  rw [hjet, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hA _ hw]
    congr 1
    unfold pd
    have hd : HasFDerivAt (fun q : E7 => pcCoord (atPoint (k := 1) v q, atPoint (k := 0) f q))
        ((pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8).comp
          ((fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
            (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p))) p :=
      (pcCoord.hasFDerivAt).comp p (hvd.hasFDerivAt.prodMk hfd.hasFDerivAt)
    exact (congrArg (fun L => L (EuclideanSpace.single j 1)) hd.fderiv).symm
  · rw [← hB _ hw]

end Existence
end EinsteinSmallDiameter
