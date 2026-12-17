import EinsteinSmallDiameter.Existence.PairChartDefsBase
import EinsteinSmallDiameter.Existence.PairChartDefsAux
import EinsteinSmallDiameter.Existence.PairChartDefsAux3
import EinsteinSmallDiameter.Existence.PairChartDefsAux4

/-!
# Pair chart layer, part A: the operator `𝔻̂` on (1-form, 0-form) and its pointwise symbol

The pair `(V, u)` of the uniform estimate for the gauge pairs is read in
charts through the 1-form `V♭ = flatφ φ V` (degree-1 reading) and the 0-form `u` (degree-0 reading).
`dhatComp φ v f` is `𝔻̂` written on a 1-form `v` (the vector field is `v♯`, `pcSharp`) and a 0-form `f`:
`(𝔻(v♯, f), d*v)`. As for `𝒟_𝖳` (`ChartSystemSymbol.lean`) the symbol is defined CONCRETELY through
the model operator, so no convention of `mextDeriv`, `wedge`, `topRatio` has to be matched by hand:
* `symDH w j x := dhatComp (const w) (p ↦ pⱼ x.1) (p ↦ pⱼ x.2) 0` (coefficient of `∂ⱼ`);
* `symBDH w L x := dhatComp (p ↦ w + L p) (const x.1) (const x.2) 0` (zero-order part).
Coordinates: `pcCoord : Λ¹ × Λ⁰ ≃ ℝ⁸`, `(v, f) ↦ (v(e₀), …, v(e₆), f())` (ordering of `dhatSymbol`:
index `7` is the function), used on BOTH sides (the output of `𝔻̂` is again a 1-form and a function).

Lemmas: `pcSharp_pcFlat`, `pcFlat_pcSharp`, `pc_coord_exists`,
`diracForm_eq_dhatComp`, `isKernelDhat0_iff_dhatComp`, `pcs_jet`, `pcs_symbols`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V8" => EuclideanSpace ℝ (Fin 8)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- **Lemma (`♯ ∘ ♭ = id`).** For every `w` (positive or not: `frame w` is
always an equivalence) `pcSharp w (pcFlat w V) = V`.
Proof: `pcFlat w V (eⱼ) = ⟪F V, F eⱼ⟫ = (FᵀF V)ⱼ`, `symGw w = F⁻¹F⁻ᵀ` entrywise (unfold `symGw`:
`∑ₗ (F⁻¹eₗ)ᵢ(F⁻¹eₗ)ⱼ`), so `∑ⱼ Gⁱʲ (FᵀFV)ⱼ = Vⁱ`; coordinates via `E7.coord`, `E7.eq_sum_e`,
`E7.inner_eq`, `ContinuousLinearEquiv.symm_apply_apply`. -/
theorem pcSharp_pcFlat (w : Alt 3) (V : E7) : pcSharp w (pcFlat w V) = V := by
  set F : E7 ≃L[ℝ] E7 := frame w with hF
  have key : ∀ i, E7.coord i (pcSharp w (pcFlat w V)) = E7.coord i V := by
    intro i
    have h1 : ∀ j, (pcFlat w V) ![E7.e j] = ⟪F V, F (E7.e j)⟫ := by
      intro j
      simp [pcFlat, hF]
    unfold pcSharp
    simp only [map_sum, map_smul, E7.coord_e, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, h1]
    simp only [symGw, ← hF]
    have h2 : ∀ l, ∑ j, E7.coord j (F.symm (E7.e l)) * ⟪F V, F (E7.e j)⟫ = E7.coord l (F V) := by
      intro l
      have : F.symm (E7.e l) = ∑ j, E7.coord j (F.symm (E7.e l)) • E7.e j := E7.eq_sum_e _
      have h3 : ⟪F V, E7.e l⟫ = ∑ j, E7.coord j (F.symm (E7.e l)) * ⟪F V, F (E7.e j)⟫ := by
        conv_lhs => rw [← F.apply_symm_apply (E7.e l), this]
        simp [map_sum, inner_sum, inner_smul_right]
      rw [← h3, E7.inner_e_right]
    calc ∑ j, (∑ l, E7.coord i (F.symm (E7.e l)) * E7.coord j (F.symm (E7.e l))) * ⟪F V, F (E7.e j)⟫
        = ∑ l, E7.coord i (F.symm (E7.e l)) * ∑ j, E7.coord j (F.symm (E7.e l)) * ⟪F V, F (E7.e j)⟫ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ l, E7.coord i (F.symm (E7.e l)) * E7.coord l (F V) := by simp only [h2]
      _ = E7.coord i V := by
          have := congrArg (fun u => E7.coord i (F.symm u)) (E7.eq_sum_e (F V))
          simp only [map_sum, map_smul, smul_eq_mul, F.symm_apply_apply] at this
          rw [this]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact E7.ext key

/-- **Lemma (`♭ ∘ ♯ = id`).** `pcFlat w (pcSharp w v) = v`.
Proof: `pcFlat w` is injective (as `pcSharp_pcFlat` shows) between spaces of equal dimension 7, or
directly: evaluate at `eₖ` (`ext` on `Alt 1` via `ContinuousAlternatingMap.ofSubsingleton`). -/
theorem pcFlat_pcSharp (w : Alt 3) (v : Alt 1) : pcFlat w (pcSharp w v) = v := by
  have hinj : Function.Injective (pcFlat w) := by
    intro a b h
    have := congrArg (pcSharp w) h
    rwa [pcSharp_pcFlat, pcSharp_pcFlat] at this
  let Φ : E7 →ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun V k => pcFlat w V ![E7.e k]
      map_add' := by
        intro a b; ext k
        simp [pcFlat, inner_add_left, inner_add_right]
      map_smul' := by
        intro c a; ext k
        simp [pcFlat, inner_smul_left, inner_smul_right] }
  have hΦ : Function.Injective Φ := by
    intro a b h
    apply hinj
    apply pcA_alt1_ext
    intro k
    exact congrFun h k
  have hdim : Module.finrank ℝ E7 = Module.finrank ℝ (Fin 7 → ℝ) := by
    rw [G2.finrank_E7.out]; simp
  obtain ⟨V, hV⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΦ
    (fun k => v ![E7.e k])
  have hV' : pcFlat w V = v := pcA_alt1_ext _ _ fun k => congrFun hV k
  rw [← hV', pcSharp_pcFlat]

/-- **Lemma.** `diracForm` is the first component of `dhatComp` on `(V♭, u)`.
Proof: `pcSharp_pcFlat` (with `flatφ_eq_pcFlat`) turns the vector field of `dhatComp` back into `V`
(`funext`), and the function of `ofFunction u` is `u` (`ContinuousAlternatingMap.constOfIsEmpty`). -/
theorem diracForm_eq_dhatComp (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3)
    (V : (x : M) → TangentSpace 𝓘₇ x) (u : M → ℝ) (x : M) :
    atPoint (k := 1) (diracForm φ V u) x =
      (dhatComp φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) x).1 := by
  have h1 : (fun y => pcSharp (atPoint φ y) (atPoint (k := 1) (flatφ φ V) y)) = V := by
    funext y
    rw [flatφ_eq_pcFlat]
    exact pcSharp_pcFlat _ _
  have h2 : (fun y => atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ u) y ![]) = u := by
    funext y
    rfl
  unfold dhatComp
  simp only
  rw [h1, h2]

/-- **Lemma.** `IsKernelDhat0` is the vanishing of `dhatComp` on `(V♭, u)`.
Proof: second components: `ofFunction g x = 0 ↔ g x = 0`. First components: `diracForm_eq_dhatComp`;
`basisForm F = 0 ↔ ∀ i, F (eᵢ) = 0` (evaluate at `eᵢ`), and `Z ↦ topRatio w (wedge (Θ(w).curryLeft Z) μ)`
is linear in `Z` (`curryLeft` linear, `wedge` bilinear, `topRatio w` linear in its top form), so
vanishing on the basis is vanishing for all `Z`. -/
theorem isKernelDhat0_iff_dhatComp (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3)
    (V : (x : M) → TangentSpace 𝓘₇ x) (u : M → ℝ) :
    IsKernelDhat0 φ V u ↔ ∀ q, dhatComp φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) q = 0 := by
  have hbasis : ∀ (f : E7 → ℝ), basisForm f = 0 ↔ ∀ i, f (E7.e i) = 0 := by
    intro f
    constructor
    · intro h i
      have := congrArg (fun a : Alt 1 => a ![E7.e i]) h
      simpa [basisForm, Finset.sum_apply, E7.coord_e] using this
    · intro h
      simp [basisForm, h]
  have hD : ∀ q, atPoint (k := 1) (diracForm φ V u) q =
      basisForm (fun Z => topRatio (φ q) (ContinuousAlternatingMap.wedge
        ((Theta (φ q)).curryLeft Z) (atPoint (k := 4) (muGen φ V u) q))) := fun q => rfl
  have hC : ∀ q, atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 φ (flatφ φ V))) q = 0 ↔
      codiff1 φ (flatφ φ V) q = 0 := by
    intro q
    constructor
    · intro h
      have := congrArg (fun a : Alt 0 => a ![]) h
      exact this
    · intro h
      apply pcA_alt0_ext
      exact h
  have hq : ∀ q, dhatComp φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) q = 0 ↔
      atPoint (k := 1) (diracForm φ V u) q = 0 ∧ codiff1 φ (flatφ φ V) q = 0 := by
    intro q
    have h1 : (dhatComp φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) q).1 =
        atPoint (k := 1) (diracForm φ V u) q := (diracForm_eq_dhatComp φ V u q).symm
    have h2 : (dhatComp φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) q).2 =
        atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 φ (flatφ φ V))) q := rfl
    rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, h1, h2, hC]
  constructor
  · rintro ⟨h1, h2⟩ q
    rw [hq, hD, hbasis]
    exact ⟨fun i => h1 q _, h2 q⟩
  · intro h
    refine ⟨fun q Z => ?_, fun q => ((hq q).1 (h q)).2⟩
    have h1 := ((hq q).1 (h q)).1
    rw [hD, hbasis] at h1
    have e : ∀ Z, topRatio (φ q) (ContinuousAlternatingMap.wedge
        ((Theta (φ q)).curryLeft Z) (atPoint (k := 4) (muGen φ V u) q) : Alt 7) =
        pcF (φ q) (Theta (φ q)) (atPoint (k := 4) (muGen φ V u) q) Z := fun Z => pcF_eq _ _ _ Z
    rw [e]
    refine (pcF_lin _ _ _ Z).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [← e, h1 i, mul_zero]

/-- **Lemma (coordinates).** `Λ¹ × Λ⁰ ≃ ℝ⁸`, `(v, f) ↦ (v(e₀), …, v(e₆), f())`.
Proof: linear equivalence with inverse `y ↦ (∑ₖ yₖ • ofSubsingleton (coord k), constOfIsEmpty y₇)`
(ext on `Alt 1` by `ContinuousAlternatingMap.ofSubsingleton`, on `Alt 0` by `Subsingleton` of
`Fin 0 → E7`); finite dimension gives continuity (`LinearEquiv.toContinuousLinearEquiv`). -/
theorem pc_coord_exists : ∃ c : (Alt 1 × Alt 0) ≃L[ℝ] V8, ∀ (x : Alt 1 × Alt 0) (m : Fin 8),
    c x m = if h : m.val < 7 then x.1 ![E7.e ⟨m.val, h⟩] else x.2 ![] := by
  exact pcA_coord

/-- The coordinates of pairs (domain and target of `𝔻̂`). -/
noncomputable def pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8 := pc_coord_exists.choose

theorem pcCoord_apply (x : Alt 1 × Alt 0) (m : Fin 8) :
    pcCoord x m = if h : m.val < 7 then x.1 ![E7.e ⟨m.val, h⟩] else x.2 ![] :=
  pc_coord_exists.choose_spec x m

/-- **Lemma (first-order structure of `𝔻̂`).** For a `C²` background `bg`
positive on the open `U` and `C¹` forms `v` (degree 1), `f` (degree 0) on `U`:
`dhatComp bg v f p = ∑ⱼ symDH (bg p) j (∂ⱼv(p), ∂ⱼf(p)) + symBDH (bg p) (Dbg p) (v p, f p)`.
Proof: copy of `csym_dT_jet` / `dTComponents_first_order` (`ChartSystemSymbolAux2.lean`,
`ChartSystemSymbol.lean`). Both components are `L_{bg}(d(E_{bg}(v,f)))` with pointwise maps:
first component `E_w(v,f) = ι_{v♯_w}Θ(w) + f()·w` (the integrand of `muGen`), `L_w(μ) =
basisForm (Z ↦ topRatio w (wedge (Θ(w).curryLeft Z) μ))`; second `E_w(v) = ∗_w v`,
`L_w(β) = −∗_w β`. On the model space `mextDeriv` of a `C¹` form is the alternation of `fderiv`
(the `csymAlt*` formulas used in `csym_dT_jet`), and the product rule splits
`∂ⱼ(E_{bg}(v,f)) = E_{bg p}(∂ⱼv, ∂ⱼf) + (DE_{bg p}[∂ⱼbg])(v,f)`; the first sum is the `symDH` term
(evaluate `symDH` with the linear forms `pⱼx`), the second the `symBDH` term (affine background,
constant forms). Smoothness of `w ↦ E_w, L_w` on positive forms: `pcSharp` via `fac_symGw_smooth`,
`csym_contDiffOn_Th` (`Θ`), `starφ` (`csym_contDiffOn_S1`-type lemmas), `topRatio`/`volφ` via frames
(`csym_smooth_of_frame`). Both components are first order in `(v,f)`, with
coefficients depending on `(bg p, Dbg p)` only, `Dbg` entering linearly in the zero-order part. -/
theorem pcs_jet {U : Set E7} (hU : IsOpen U) (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1) (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0)
    (hbg : ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) U)
    (hpos : ∀ p ∈ U, IsPositive (atPoint (k := 3) bg p))
    (hv : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) v p) U)
    (hf : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) f p) U) {p : E7} (hp : p ∈ U) :
    dhatComp bg v f p =
      ∑ j, symDH (atPoint (k := 3) bg p) j
          (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p (EuclideanSpace.single j 1),
            fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p (EuclideanSpace.single j 1)) +
        symBDH (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
          (atPoint (k := 1) v p, atPoint (k := 0) f p) := by
  exact pc_jet hU bg v f hbg hpos hv hf hp

/-- `pcCoord` as a continuous linear map. -/
noncomputable def pcToL : (Alt 1 × Alt 0) →L[ℝ] V8 := (pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).toContinuousLinearMap

/-- `pcCoord⁻¹` as a continuous linear map. -/
noncomputable def pcOfL : V8 →L[ℝ] (Alt 1 × Alt 0) :=
  ((pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).symm).toContinuousLinearMap

theorem pcToL_apply (x : Alt 1 × Alt 0) : pcToL x = pcCoord x := rfl

theorem pcOfL_apply (y : V8) : pcOfL y = pcCoord.symm y := rfl

/-- **Lemma (the symbols as smooth families of matrices).** There are maps
`symA w j`, `symB w L : ℝ⁸ →L ℝ⁸` representing `symDH w j`, `symBDH w L` in the coordinates `pcCoord`
at positive `w`, with `w ↦ symA w j` smooth on positive forms and `(w, L) ↦ symB w L` smooth on
positive forms `× univ`.
Proof: linearity of `symDH w j`, `symBDH w L` in `x` (`mextDeriv` additive and homogeneous on `C¹`
forms, `pcSharp`, `starφ`, `curryLeft`, `wedge`, `topRatio` linear; as `csym_symDT_linear`); define
`symA w j := pcCoord ∘ symDH w j ∘ pcCoord⁻¹` as a CLM (finite dimension) for positive `w` (and `0`
otherwise); smoothness from the explicit formulas of `pcs_jet` (`symDH w j x = L_w(eʲ ∧ E_w(x))`,
`symBDH w L x = ∑ⱼ L_w(eʲ ∧ (DE_w[L eⱼ]) x)`), each a composition of smooth maps of `w` on the open
set of positive forms (`isOpen_setOf_isPositive`). -/
theorem pcs_symbols :
    ∃ (symA : Alt 3 → Fin 7 → (V8 →L[ℝ] V8)) (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V8 →L[ℝ] V8)),
      (∀ w, IsPositive w → ∀ j x, symA w j (pcCoord x) = pcCoord (symDH w j x)) ∧
      (∀ w, IsPositive w → ∀ L x, symB w L (pcCoord x) = pcCoord (symBDH w L x)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w}) ∧
      ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2)
        ({w | IsPositive w} ×ˢ univ) := by
  refine ⟨fun w j => pcToL.comp ((pcDH w j).comp pcOfL),
    fun w L => pcToL.comp ((pcDB w L).comp pcOfL), ?_, ?_, ?_, ?_⟩
  · intro w hw j x
    have h2 : pcDH w j x = symDH w j x := by rw [pcDH_apply, pc_symDH_eq hw]
    have h3 : (pcToL.comp ((pcDH w j).comp pcOfL)) (pcCoord x) = pcCoord (pcDH w j x) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pcOfL_apply,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [h3, h2]
  · intro w hw L x
    have h2 : pcDB w L x = symBDH w L x := by rw [pcDB_eq hw, pc_symBDH_eq hw]
    have h3 : (pcToL.comp ((pcDB w L).comp pcOfL)) (pcCoord x) = pcCoord (pcDB w L x) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pcOfL_apply,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [h3, h2]
  · intro j
    exact pc_symA_smooth pcToL pcOfL j
  · exact pc_symB_smooth pcToL pcOfL

end Existence
end EinsteinSmallDiameter
