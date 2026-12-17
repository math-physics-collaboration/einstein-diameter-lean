import EinsteinSmallDiameter.Approx.Inputs
import EinsteinSmallDiameter.Assembly.Potentials
import EinsteinSmallDiameter.Construction.Coframe
import EinsteinSmallDiameter.Approx.FormsAux
import EinsteinSmallDiameter.Approx.FormsAuxC
import EinsteinSmallDiameter.Approx.GreenUnit
import EinsteinSmallDiameter.Nil.Transport2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The potentials and the bulk form `φ_add`

* `cutoff t = 1 − smoothTransition(t − 1)` (`= 1` on `(−∞,1]`, `= 0` on `[2,∞)`), the cut-off `χ`.
* The base Green function is the witness of `exists_green_unit` for the unit square
  lattice (`k₂ = k₃`, so `L₂ = L₃` and `Λ_σ = 2L₂ℤ²`), rescaled: `G_σ(x) = G₁(x/(2L₂))`
  (this differs from the zero-mean normalisation by an additive constant, which only shifts
  `h̄^reg` by `O(ε)` and changes no estimate).
* The array part uses the *oscillating* part of `Potentials.arrayPot`: `H^ch(X) = ε·osc(X/L_T)`,
  `osc(Y) = arrayPot Y − 2 log(ρ_Y/4) − 2γ_E` (at unit scale).
* `hσ y = 2ε G_σ(L₂y⁴, L₃y⁵) + Σ_{a,b even} χ(ρ_{ab}/ρ₀) H^ch(X_{ab}(y))`, `ρ₀ = L₂/4`, with
  `X_{ab}(y) = XP((0,0,0,a,b,0)⁻¹·y)`; `h_F = h_σ ∘ Φ_F⁻¹`; `c_F = 1 + Σ_{F' ≠ F} h_{F'}`.
* `phiAdd p = θ∧J₀ + Σ_F c_F V_F` on the bulk cover, with `θ = thetaCover`, `e^{i+1} = coframeCover i`.
-/

open scoped ContDiff Manifold
open Real

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil Assembly.Potentials

/-- The cut-off `χ`: `1` on `(−∞, 1]`, `0` on `[2, ∞)`, smooth. -/
noncomputable def cutoff (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

/-- **Lemma (E1 for the fixed square lattice).** For the unit square lattice `ℤ²` there are `G, g : ℝ² → ℝ` with: `G` periodic
in both coordinate directions, smooth off `ℤ²`, `ΔG = −2π` off `ℤ²` (i.e. `ΔG = 2π(Σ_λ δ_λ − 1)`),
`g` smooth on `B(0, 1/2)` with `G = log|x| + g` there (`x ≠ 0`), and `|D^k g| ≤ C` on `B(0,1/2)` for
`k ≤ 6`. No uniformity in the lattice is needed: the family has `L₂ = L₃` (`FamilyScales.L2_eq_L3`), so
after scaling by `1/(2L₂)` the base lattice is always `ℤ²`.

Proof plan: `G = Σ_λ χ(|x−λ|) log|x−λ|` (locally finite) `+ u` with `Δu = f := −2π − Σ_λ Δ(χ log)(x−λ)`,
`f` smooth, periodic, of mean zero (Green's formula on the unit cell); solve by Fourier series on the
torus (`fourierCoeff`, rapid decay of the coefficients of a smooth periodic function), `u = Σ
f̂(n)/(−4π²|n|²) e_n`, derivatives by summing `|n|^k |f̂(n)|/|n|²`. Libraries: `InnerProductSpace`
Laplacian (`Δ`), `fourierCoeff`, `hasSum_fourier_series_of_summable`, `Real.log`. -/
theorem exists_green_unit :
    ∃ (G g : Assembly.Potentials.E2 → ℝ) (C : ℝ),
      (∀ x, G (x + EuclideanSpace.single 0 1) = G x) ∧
      (∀ x, G (x + EuclideanSpace.single 1 1) = G x) ∧
      ContDiffOn ℝ ∞ G (Assembly.Potentials.rectLattice 1 1)ᶜ ∧
      (∀ x ∉ Assembly.Potentials.rectLattice 1 1, Laplacian.laplacian G x = -2 * Real.pi) ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 2), x ≠ 0 → G x = Real.log ‖x‖ + g x) ∧
      (∀ k ≤ 6, ∀ x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 2),
        ‖iteratedFDeriv ℝ k g x‖ ≤ C) :=
  exists_green_unit'

/-- The unit-lattice Green function (witness of `exists_green_unit`). -/
noncomputable def green1 : Assembly.Potentials.E2 → ℝ := Classical.choose exists_green_unit

/-- The oscillating part of the unit array potential, `osc(Y) = 𝔥₁(Y) − 2 log(ρ/4) − 2γ_E`. -/
noncomputable def osc (Y : Assembly.Potentials.E3) : ℝ :=
  arrayPot Y - (2 * Real.log (rhoAx Y / 4) + 2 * Real.eulerMascheroniConstant)

/-- The point `(x⁴, x⁵, x⁶)` of `E3` (transverse coordinates). -/
noncomputable def mk3 (x y z : ℝ) : Assembly.Potentials.E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

/-- The transverse coordinates of the array `(a, b)` of the family `σ` (third coordinate `z_b`). -/
noncomputable def Xarr (P : Params) (a b : ℤ) (y : H) : Assembly.Potentials.E3 :=
  mk3 (XP P.L2 P.L3 P.LT ((⟨0, 0, 0, a, b, 0⟩ : H)⁻¹ * y)).1
    (XP P.L2 P.L3 P.LT ((⟨0, 0, 0, a, b, 0⟩ : H)⁻¹ * y)).2.1
    (XP P.L2 P.L3 P.LT ((⟨0, 0, 0, a, b, 0⟩ : H)⁻¹ * y)).2.2

/-- The RAW formula for the potential `h_σ` (base part plus the cut-off oscillating array parts; even labels
`a = 2m`, `b = 2n`). Correct OFF the axes `{y⁴ ∈ 2ℤ, y⁵ ∈ 2ℤ}` only: at an axis point `green1` takes its
unconstrained value at a lattice point and `osc` uses `Real.log 0 = 0`, so the logarithms of the two parts do not
cancel (see `hσ`). -/
noncomputable def hσraw (P : Params) (y : H) : ℝ :=
  2 * Scales.ε P * green1 ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)]) +
    ∑' mn : ℤ × ℤ, cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) y) / (P.L2 / 4)) *
      (Scales.ε P * osc ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y))

/-- The value of the regular part `g` of the unit Green function at `0` (witness of `exists_green_unit`). -/
noncomputable def greenG0 : ℝ := Classical.choose (Classical.choose_spec exists_green_unit) 0

/-- **Axis correction of `h_σ`** (the raw definition `hσ = hσraw` would be discontinuous at the
axes). On the axes `{(y⁴, y⁵)/2 ∈ ℤ²}` `h_σ` is the limit of the raw formula: near the axis of the array
`λ`, `2ε·green1(x) = 2ε(log|x−λ| + g(x−λ))` and `ε·osc(X_b/L_T) ∋ −2ε log(ρ_b/(4L_T))` with `ρ_b = 2L₂|x−λ|` (`L₂ = L₃`), so
the logarithms cancel to `−2ε log(L₂/(2L_T))`; the raw formula instead puts `2ε·green1(λ) = 2ε·green1(0)` and
`log 0 = 0`. The difference `2ε(g(0) − green1(0) − log(L₂/(2L_T)))` is added on the axes, `0` elsewhere. -/
noncomputable def hσAxis (P : Params) (y : H) : ℝ :=
  open Classical in
  if (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)] ∈
      Assembly.Potentials.rectLattice 1 1 then
    2 * Scales.ε P * (greenG0 - green1 0 - Real.log (P.L2 / (2 * P.LT)))
  else 0

/-- The potential `h_σ` of the family `σ`: the raw formula with the axis correction, so that (for
`L₂ = L₃`) it equals the regular expression `h̄^r + Σ_b χ_b(ε·arrayPot(X_b/L_T) − 2εγ)` at every point off the planes
(lemma `Curv.hσ_eq_reg`, file `BulkTorsionSmooth.lean`). -/
noncomputable def hσ (P : Params) (y : H) : ℝ := hσraw P y + hσAxis P y

/-- Off the axes, `h_σ` is the raw formula. -/
theorem hσ_eq_raw (P : Params) (y : H)
    (h : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)] ∉
      Assembly.Potentials.rectLattice 1 1) : hσ P y = hσraw P y := by
  unfold hσ hσAxis
  rw [if_neg h, add_zero]

/-- `h_F = h_σ ∘ Φ_F⁻¹`. -/
noncomputable def hF (P : Params) (F : Fam) (y : H) : ℝ := hσ P ((Phi F)⁻¹ y)

/-- `c_F = 1 + Σ_{F' ≠ F} h_{F'}`. -/
noncomputable def cF (P : Params) (F : Fam) (y : H) : ℝ :=
  1 + ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hF P F' y

/-- The bulk coframe `e^{i+1}` on the bulk cover (`coframeCover`), as an element of `Λ¹(ℝ⁷)*`. -/
noncomputable def eC {I : ConstructionInput} (i : Fin 6) (p : BulkCover I.D) : Existence.Alt 1 :=
  Existence.atPoint (coframeCover I.D i) p

/-- Wedge of two 1-forms. -/
noncomputable def w11 (u v : Existence.Alt 1) : Existence.Alt 2 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 1) u v

/-- Wedge of a 1-form and a 2-form. -/
noncomputable def w12 (u : Existence.Alt 1) (v : Existence.Alt 2) : Existence.Alt 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) u v

/-- `e^{abc}` on the bulk cover (indices given as `Fin 6`, `i ↦ e^{i+1}`). -/
noncomputable def e3 {I : ConstructionInput} (a b c : Fin 6) (p : BulkCover I.D) : Existence.Alt 3 :=
  w12 (eC a p) (w11 (eC b p) (eC c p))

/-- The bulk structure `φ_add = θ ∧ J₀ + Σ_F c_F V_F`,
`J₀ = −e¹⁶ − e²⁴ + e³⁵`, `V = e¹²³, e¹⁴⁵, e³⁴⁶, e²⁵⁶` for `σ, σθ₃, σθ₁, σθ₂`. -/
noncomputable def phiAdd (I : ConstructionInput) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3 :=
  fun p ↦
    let J0 : Existence.Alt 2 := -w11 (eC 0 p) (eC 5 p) - w11 (eC 1 p) (eC 3 p) + w11 (eC 2 p) (eC 4 p)
    let y := bulkProj I.D p
    (w12 (Existence.atPoint (thetaCover I.D).val p) J0 +
      cF I.P Fam.F0 y • e3 0 1 2 p + cF I.P Fam.F3 y • e3 0 3 4 p +
      cF I.P Fam.F1 y • e3 2 3 5 p + cF I.P Fam.F2 y • e3 1 4 5 p : Existence.Alt 3)

/-! ### Helpers for `hF_invariant` (term-by-term symmetry of `hσ`; prefix `fa_`/`fa`) -/

section FaHelpers

open FormsAuxGreen FormsAuxArr
open H

theorem fa_mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := by simp [mk3]
theorem fa_mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := by simp [mk3]
theorem fa_mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := by simp [mk3]

theorem fa_Xarr0 (P : Params) (a b : ℤ) (y : H) : Xarr P a b y 0 = P.L2 * (y.y4 - a) := by
  simp only [Xarr, fa_mk3_0, XP, mul_y4, inv_y4]; ring
theorem fa_Xarr1 (P : Params) (a b : ℤ) (y : H) : Xarr P a b y 1 = P.L3 * (y.y5 - b) := by
  simp only [Xarr, fa_mk3_1, XP, mul_y5, inv_y5]; ring
theorem fa_Xarr2 (P : Params) (a b : ℤ) (y : H) :
    Xarr P a b y 2 = P.LT * (y.y6 - y.y2 * (y.y5 - b) - y.y3 * (y.y4 - a)) := by
  simp only [Xarr, fa_mk3_2, XP, mul_y1, mul_y2, mul_y3, mul_y4, mul_y5, mul_y6, inv_y1, inv_y2, inv_y3, inv_y4, inv_y5, inv_y6]; ring

/-- one term of the array sum -/
noncomputable def faTm (P : Params) (a b : ℤ) (y : H) : ℝ :=
  cutoff (rhoAx (Xarr P a b y) / (P.L2 / 4)) * (Scales.ε P * osc ((1 / P.LT) • Xarr P a b y))

theorem fa_hσraw_eq (P : Params) (y : H) : hσraw P y =
    2 * Scales.ε P * green1 ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)]) +
    ∑' mn : ℤ × ℤ, faTm P (2 * mn.1) (2 * mn.2) y := rfl

theorem fa_osc_congr (Y Y' : Assembly.Potentials.E3) (h0 : Y 0 ^ 2 = Y' 0 ^ 2) (h1 : Y 1 ^ 2 = Y' 1 ^ 2) (k : ℤ)
    (h2 : Y 2 = Y' 2 + 2 * k ∨ Y 2 = - Y' 2 + 2 * k) : osc Y = osc Y' := by
  have hr : rhoAx Y = rhoAx Y' := by unfold rhoAx; rw [h0, h1]
  unfold osc
  rw [hr]
  congr 1
  have e : arrayPot Y = arrayPot (Y - (2 * k : ℝ) • ez) := by
    rw [← arrayPot_shift_int (Y - (2 * k : ℝ) • ez) k, sub_add_cancel]
  rw [e]
  refine arrayPot_symm _ _ ?_ ?_ ?_
  · simpa [ez] using h0
  · simpa [ez] using h1
  · rcases h2 with h | h
    · left; simp [ez, h]
    · right; simp [ez, h]

theorem fa_Tm_congr (P : Params) (a b a' b' : ℤ) (y y' : H)
    (h0 : Xarr P a b y 0 ^ 2 = Xarr P a' b' y' 0 ^ 2) (h1 : Xarr P a b y 1 ^ 2 = Xarr P a' b' y' 1 ^ 2)
    (k : ℤ) (h2 : Xarr P a b y 2 = Xarr P a' b' y' 2 + 2 * k * P.LT ∨
      Xarr P a b y 2 = - Xarr P a' b' y' 2 + 2 * k * P.LT) :
    faTm P a b y = faTm P a' b' y' := by
  have hr : rhoAx (Xarr P a b y) = rhoAx (Xarr P a' b' y') := by unfold rhoAx; rw [h0, h1]
  have hL := P.LT_pos.ne'
  have ho : osc ((1 / P.LT) • Xarr P a b y) = osc ((1 / P.LT) • Xarr P a' b' y') := by
    refine fa_osc_congr _ _ ?_ ?_ k ?_
    · simp [mul_pow, h0]
    · simp [mul_pow, h1]
    · rcases h2 with h | h
      · left; simp [h]; field_simp
      · right; simp [h]; field_simp
  unfold faTm
  rw [hr, ho]

/-! generator lemmas for the terms -/

theorem fa_Tm_sigma (P : Params) (a b : ℤ) (y : H) : faTm P a b (sigma y) = faTm P (-a) (-b) y := by
  refine fa_Tm_congr P _ _ _ _ _ _ ?_ ?_ 0 (Or.inr ?_)
  · simp only [fa_Xarr0, sigma_apply] <;> push_cast <;> ring
  · simp only [fa_Xarr1, sigma_apply] <;> push_cast <;> ring
  · simp only [fa_Xarr2, sigma_apply] <;> push_cast <;> ring

theorem fa_Tm_theta1 (P : Params) (a b : ℤ) (y : H) : faTm P a b (theta1 y) = faTm P (-a) b y := by
  refine fa_Tm_congr P _ _ _ _ _ _ ?_ ?_ a (Or.inr ?_)
  · simp only [fa_Xarr0, theta1_apply] <;> push_cast <;> ring
  · simp only [fa_Xarr1, theta1_apply] <;> push_cast <;> ring
  · simp only [fa_Xarr2, theta1_apply] <;> push_cast <;> ring

theorem fa_Tm_theta2 (P : Params) (a b : ℤ) (y : H) : faTm P a b (theta2 y) = faTm P a (-b) y := by
  refine fa_Tm_congr P _ _ _ _ _ _ ?_ ?_ b (Or.inr ?_)
  · simp only [fa_Xarr0, theta2_apply] <;> push_cast <;> ring
  · simp only [fa_Xarr1, theta2_apply] <;> push_cast <;> ring
  · simp only [fa_Xarr2, theta2_apply] <;> push_cast <;> ring

theorem fa_Tm_gam (P : Params) (a b u v m n p r : ℤ) (y : H) :
    faTm P a b (gam u v m n p r * y) = faTm P (a - 2 * n) (b - 2 * r) y := by
  refine fa_Tm_congr P _ _ _ _ _ _ ?_ ?_ (v - 2 * m * r + m * b - 2 * p * n + p * a) (Or.inl ?_)
  · simp only [fa_Xarr0, gam, mul_y4] <;> push_cast <;> ring
  · simp only [fa_Xarr1, gam, mul_y5] <;> push_cast <;> ring
  · simp only [fa_Xarr2, gam, mul_y6, mul_y2, mul_y3, mul_y4, mul_y5] <;> push_cast <;> ring


/-! the base part -/

/-- the point `(a, b)` of `ℝ²` -/
noncomputable def faVec2 (a b : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

theorem fa_green1_props : ∃ g, GProps green1 g := by
  obtain ⟨g, C, h0, h1, h2, h3, h4, h5, h6⟩ := Classical.choose_spec exists_green_unit
  exact ⟨g, ⟨h0, h1, h2, h3, h4, h5⟩⟩

theorem fa_green_flip0 (a b : ℝ) : green1 (faVec2 (-a) b) = green1 (faVec2 a b) := by
  obtain ⟨g, hg⟩ := fa_green1_props
  have := hg.flip_eq 0 (faVec2 a b)
  have e : flipE 0 (faVec2 a b) = faVec2 (-a) b := by
    ext j; fin_cases j <;> simp [flipE_apply, faVec2]
  rwa [e] at this

theorem fa_green_flip1 (a b : ℝ) : green1 (faVec2 a (-b)) = green1 (faVec2 a b) := by
  obtain ⟨g, hg⟩ := fa_green1_props
  have := hg.flip_eq 1 (faVec2 a b)
  have e : flipE 1 (faVec2 a b) = faVec2 a (-b) := by
    ext j; fin_cases j <;> simp [flipE_apply, faVec2]
  rwa [e] at this

theorem fa_green_shift (a b : ℝ) (n r : ℤ) : green1 (faVec2 (a + n) (b + r)) = green1 (faVec2 a b) := by
  obtain ⟨g, hg⟩ := fa_green1_props
  have e : faVec2 a b + (n : ℝ) • EuclideanSpace.single 0 1 + (r : ℝ) • EuclideanSpace.single 1 1 =
      faVec2 (a + n) (b + r) := by
    ext j; fin_cases j <;> simp [faVec2]
  rw [← e, hg.per_int1, hg.per_int0]

/-- base part of `hσ` when `L₂ = L₃`. -/
theorem fa_hσraw_eq' (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσraw P y =
    2 * Scales.ε P * green1 (faVec2 (y.y4 / 2) (y.y5 / 2)) +
    ∑' mn : ℤ × ℤ, faTm P (2 * mn.1) (2 * mn.2) y := by
  rw [fa_hσraw_eq]
  have hL := P.L2_pos.ne'
  have e : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)] =
      faVec2 (y.y4 / 2) (y.y5 / 2) := by
    unfold faVec2
    rw [← h23]
    have : (![P.L2 * y.y4 / (2 * P.L2), P.L2 * y.y5 / (2 * P.L2)] : Fin 2 → ℝ) = ![y.y4 / 2, y.y5 / 2] := by
      ext j; fin_cases j <;> simp <;> field_simp
    rw [this]
  rw [e]

theorem fa_hσraw_of_parts (P : Params) (h23 : P.L2 = P.L3) (z y : H)
    (hA : green1 (faVec2 (z.y4 / 2) (z.y5 / 2)) = green1 (faVec2 (y.y4 / 2) (y.y5 / 2)))
    (hB : ∑' mn : ℤ × ℤ, faTm P (2 * mn.1) (2 * mn.2) z = ∑' mn : ℤ × ℤ, faTm P (2 * mn.1) (2 * mn.2) y) :
    hσraw P z = hσraw P y := by
  rw [fa_hσraw_eq' P h23 z, fa_hσraw_eq' P h23 y, hA, hB]

theorem fa_hσraw_sigma (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσraw P (sigma y) = hσraw P y := by
  refine fa_hσraw_of_parts P h23 _ _ ?_ ?_
  · simp only [sigma_apply]
    rw [show -y.y4 / 2 = -(y.y4 / 2) by ring, show -y.y5 / 2 = -(y.y5 / 2) by ring,
      fa_green_flip1, fa_green_flip0]
  · simp_rw [fa_Tm_sigma]
    have : ∀ mn : ℤ × ℤ, faTm P (-(2 * mn.1)) (-(2 * mn.2)) y =
        (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y) (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ) mn) := by
      intro mn; simp [Int.mul_neg]
    rw [tsum_congr this]
    exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)) (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y)

theorem fa_hσraw_theta1 (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσraw P (theta1 y) = hσraw P y := by
  refine fa_hσraw_of_parts P h23 _ _ ?_ ?_
  · simp only [theta1_apply]
    rw [show -y.y4 / 2 = -(y.y4 / 2) by ring, fa_green_flip0]
  · simp_rw [fa_Tm_theta1]
    have : ∀ mn : ℤ × ℤ, faTm P (-(2 * mn.1)) (2 * mn.2) y =
        (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y) (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ) mn) := by
      intro mn; simp [Int.mul_neg]
    rw [tsum_congr this]
    exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)) (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y)

theorem fa_hσraw_theta2 (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσraw P (theta2 y) = hσraw P y := by
  refine fa_hσraw_of_parts P h23 _ _ ?_ ?_
  · simp only [theta2_apply]
    rw [show -y.y5 / 2 = -(y.y5 / 2) by ring, fa_green_flip1]
  · simp_rw [fa_Tm_theta2]
    have : ∀ mn : ℤ × ℤ, faTm P (2 * mn.1) (-(2 * mn.2)) y =
        (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ) mn) := by
      intro mn; simp [Int.mul_neg]
    rw [tsum_congr this]
    exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y)

theorem fa_hσraw_gam (P : Params) (h23 : P.L2 = P.L3) (u v m n p r : ℤ) (y : H) :
    hσraw P (gam u v m n p r * y) = hσraw P y := by
  refine fa_hσraw_of_parts P h23 _ _ ?_ ?_
  · have e : ((gam u v m n p r * y).y4 / 2) = y.y4 / 2 + n := by simp [gam]; ring
    have e' : ((gam u v m n p r * y).y5 / 2) = y.y5 / 2 + r := by simp [gam]; ring
    rw [e, e', fa_green_shift]
  · simp_rw [fa_Tm_gam]
    have : ∀ mn : ℤ × ℤ, faTm P (2 * mn.1 - 2 * n) (2 * mn.2 - 2 * r) y =
        (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y)
          (Equiv.prodCongr (Equiv.subRight n) (Equiv.subRight r) mn) := by
      intro mn; simp [mul_sub]
    rw [tsum_congr this]
    exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.subRight n) (Equiv.subRight r)) (fun mn' : ℤ × ℤ => faTm P (2 * mn'.1) (2 * mn'.2) y)


/-! axis correction: invariance -/
theorem fa_axis_eq' (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσAxis P y =
    (open Classical in if faVec2 (y.y4 / 2) (y.y5 / 2) ∈ Assembly.Potentials.rectLattice 1 1 then
      2 * Scales.ε P * (greenG0 - green1 0 - Real.log (P.L2 / (2 * P.LT))) else 0) := by
  have hL := P.L2_pos.ne'
  have e : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.L2 * y.y4 / (2 * P.L2), P.L3 * y.y5 / (2 * P.L2)] =
      faVec2 (y.y4 / 2) (y.y5 / 2) := by
    unfold faVec2
    rw [← h23]
    have : (![P.L2 * y.y4 / (2 * P.L2), P.L2 * y.y5 / (2 * P.L2)] : Fin 2 → ℝ) = ![y.y4 / 2, y.y5 / 2] := by
      ext j; fin_cases j <;> simp <;> field_simp
    rw [this]
  unfold hσAxis
  rw [e]

theorem fa_mem_iff (a b : ℝ) : faVec2 a b ∈ Assembly.Potentials.rectLattice 1 1 ↔ ∃ m n : ℤ, a = m ∧ b = n := by
  simp [Assembly.Potentials.rectLattice, faVec2]

theorem fa_axis_of_mem (P : Params) (h23 : P.L2 = P.L3) (z y : H)
    (h : faVec2 (z.y4 / 2) (z.y5 / 2) ∈ Assembly.Potentials.rectLattice 1 1 ↔
      faVec2 (y.y4 / 2) (y.y5 / 2) ∈ Assembly.Potentials.rectLattice 1 1) : hσAxis P z = hσAxis P y := by
  rw [fa_axis_eq' P h23 z, fa_axis_eq' P h23 y]
  by_cases hy : faVec2 (y.y4 / 2) (y.y5 / 2) ∈ Assembly.Potentials.rectLattice 1 1
  · rw [if_pos (h.2 hy), if_pos hy]
  · rw [if_neg (fun hz ↦ hy (h.1 hz)), if_neg hy]

theorem fa_hσ_sigma (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσ P (sigma y) = hσ P y := by
  unfold hσ
  rw [fa_hσraw_sigma P h23 y, fa_axis_of_mem P h23 _ _ ?_]
  simp only [sigma_apply, fa_mem_iff]
  constructor
  · rintro ⟨m, n, h1, h2⟩; exact ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨m, n, h1, h2⟩; exact ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩

theorem fa_hσ_theta1 (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσ P (theta1 y) = hσ P y := by
  unfold hσ
  rw [fa_hσraw_theta1 P h23 y, fa_axis_of_mem P h23 _ _ ?_]
  simp only [theta1_apply, fa_mem_iff]
  constructor
  · rintro ⟨m, n, h1, h2⟩; exact ⟨-m, n, by push_cast; linarith, h2⟩
  · rintro ⟨m, n, h1, h2⟩; exact ⟨-m, n, by push_cast; linarith, h2⟩

theorem fa_hσ_theta2 (P : Params) (h23 : P.L2 = P.L3) (y : H) : hσ P (theta2 y) = hσ P y := by
  unfold hσ
  rw [fa_hσraw_theta2 P h23 y, fa_axis_of_mem P h23 _ _ ?_]
  simp only [theta2_apply, fa_mem_iff]
  constructor
  · rintro ⟨m, n, h1, h2⟩; exact ⟨m, -n, h1, by push_cast; linarith⟩
  · rintro ⟨m, n, h1, h2⟩; exact ⟨m, -n, h1, by push_cast; linarith⟩

theorem fa_hσ_gam (P : Params) (h23 : P.L2 = P.L3) (u v m n p r : ℤ) (y : H) :
    hσ P (gam u v m n p r * y) = hσ P y := by
  unfold hσ
  rw [fa_hσraw_gam P h23 u v m n p r y, fa_axis_of_mem P h23 _ _ ?_]
  have e : ((gam u v m n p r * y).y4 / 2) = y.y4 / 2 + n := by simp [gam]; ring
  have e' : ((gam u v m n p r * y).y5 / 2) = y.y5 / 2 + r := by simp [gam]; ring
  rw [e, e', fa_mem_iff, fa_mem_iff]
  constructor
  · rintro ⟨a, b, h1, h2⟩; exact ⟨a - n, b - r, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨a, b, h1, h2⟩; exact ⟨a + n, b + r, by push_cast; linarith, by push_cast; linarith⟩

/-- the stabiliser of `hσ P` in the permutation group of `H` -/
def faStab (P : Params) : Subgroup (Equiv.Perm H) where
  carrier := {g | ∀ y, hσ P (g y) = hσ P y}
  mul_mem' := by
    intro a b ha hb y
    show hσ P (a (b y)) = hσ P y
    rw [ha, hb]
  one_mem' := fun y => rfl
  inv_mem' := by
    intro a ha y
    have := ha (a⁻¹ y)
    rw [show a (a⁻¹ y) = y from by simp] at this
    exact this.symm

theorem fa_Pihat_le (P : Params) (h23 : P.L2 = P.L3) : Pihat ≤ faStab P := by
  have hPi : Pi ≤ faStab P := by
    unfold Pi
    rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · obtain ⟨γ, hγ, rfl⟩ := (mem_GammaP_iff g).1 hg
      obtain ⟨u, v, m, n, p, r, rfl, -, -, -⟩ := hγ
      intro y
      exact fa_hσ_gam P h23 u v m n p r y
    · rcases hg with rfl | rfl
      · exact fun y => fa_hσ_theta1 P h23 y
      · exact fun y => fa_hσ_theta2 P h23 y
  unfold Pihat
  rw [Subgroup.closure_le]
  rintro g (hg | rfl)
  · exact hPi hg
  · exact fun y => fa_hσ_sigma P h23 y

theorem fa_conj_mem (F : Fam) {g : Equiv.Perm H} (hg : g ∈ Pihat) : (Phi F)⁻¹ * g * Phi F ∈ Pihat := by
  cases F with
  | F0 => simpa [Phi] using hg
  | F3 => exact ((Phi3_normalises).2.2 g hg).2
  | F1 => exact ((Phi1_normalises).2.2 g hg).2
  | F2 => exact ((Phi2_normalises).2.2 g hg).2

theorem fa_hF_invariant (P : Params) (h23 : P.L2 = P.L3) (F : Fam) {g : Equiv.Perm H}
    (hg : g ∈ Pihat) (y : H) : hF P F (g y) = hF P F y := by
  have h1 := fa_Pihat_le P h23 (fa_conj_mem F hg) ((Phi F)⁻¹ y)
  have e : ((Phi F)⁻¹ * g * Phi F) ((Phi F)⁻¹ y) = (Phi F)⁻¹ (g y) := by
    simp [Equiv.Perm.mul_apply]
  unfold hF
  rw [← e]
  exact h1


end FaHelpers

/-- **Lemma.** The potentials are `Π̂`-invariant: `h_F ∘ π = h_F` for
`π ∈ Π̂` (hence `c_F ∘ π = c_F` and `φ_add` is invariant).

Proof plan: for `π = L_δ ∘ g ∈ Π̂` mapping a plane `P` to `P'`, `X_{P'} ∘ π = g(X_P)` with `g` a
diagonal sign matrix (finite computation with the group law, the eight coset types of the lemma on the groups `Π ⊂ Π̂`,
(c), `Nil.Pihat`); `G_σ` is even in each variable and periodic, `osc` is even in `z` and
`2`-periodic (`arrayPot_props`), `cutoff ∘ ρ` permuted; transport to other families by `Phi`
(which normalises `Π̂`, `Nil/Transport2.lean`). `green1` is even under `x ↦ −x` and under the reflections
and the swap of `ℤ²` (each symmetry `R` gives a bounded periodic harmonic `G∘R − G`, hence a constant `c`,
and `R² = id` forces `c = 0`); at lattice points (junk values) use periodicity.
Hypothesis `L₂ = L₃`: the base argument of `green1` is `(y⁴/2, (L₃/L₂)y⁵/2)`, which is
`ℤ²`-periodic under the translations `y⁵ ↦ y⁵ + 2` of `Π̂` only if `L₂ = L₃`; without it the statement is
false. -/
theorem hF_invariant (P : Params) (h23 : P.L2 = P.L3) (F : Fam) {g : Equiv.Perm H} (hg : g ∈ Pihat) (y : H) :
    hF P F (g y) = hF P F y :=
  fa_hF_invariant P h23 F hg y

section FcGlue
open FormsAuxGreen

theorem fcC_cutoff_props : (∀ t, 0 ≤ cutoff t ∧ cutoff t ≤ 1) ∧ (∀ t, t ≤ 1 → cutoff t = 1) ∧
    (∀ t, 2 ≤ t → cutoff t = 0) := by
  refine ⟨fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold cutoff
    constructor
    · linarith [Real.smoothTransition.le_one (t - 1)]
    · linarith [Real.smoothTransition.nonneg (t - 1)]
  · unfold cutoff
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  · unfold cutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem fcC_hrel (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.ε P * P.L2 ^ 2 = 5 / (2 * Real.pi) * P.LT ^ 2 := by
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  unfold Scales.ε
  rw [hgs]
  unfold Scales.mt
  rw [← h23]
  field_simp

/-- `hσraw` at a point whose arrays/charges are all at transverse distance `≥ L_T/8`. -/
theorem fcC_hσraw_bound {G g : E2 → ℝ} (hGP : GProps G g) (hG : green1 = G) (Cg : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : E2) (1 / 2), ‖iteratedFDeriv ℝ 0 g x‖ ≤ Cg) :
    ∃ C : ℝ, ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
      ∀ z : H, (∀ (a b c : ℤ), a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
        P.LT / 8 ≤ Real.sqrt ((P.L2 * z.y4 - P.L2 * a) ^ 2 + (P.L3 * z.y5 - P.L3 * b) ^ 2 +
          (P.LT * (z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a))) ^ 2)) →
      |hσraw P z| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) := by
  obtain ⟨C, hC⟩ := fcC_main hGP Cg hg
  refine ⟨C, fun P h23 hgs z hz => ?_⟩
  obtain ⟨hχ, hχ1, hχ2⟩ := fcC_cutoff_props
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 < Scales.ε P := div_pos P.gs_pos hLT
  have hrel := fcC_hrel P h23 hgs
  have key := hC P.L2 P.LT (Scales.ε P) cutoff hLT P.L2_ge hε hrel hχ hχ1 hχ2 z.y4 z.y5
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.L2 * z.y4 / (2 * P.L2), P.L3 * z.y5 / (2 * P.L2)])
    (fun mn => Xarr P (2 * mn.1) (2 * mn.2) z) ?_ ?_ ?_ ?_ ?_
  · unfold hσraw osc
    rw [hG]
    exact key
  · simp; field_simp
  · simp; rw [← h23]; field_simp
  · intro mn; rw [fa_Xarr0]; push_cast; ring
  · intro mn; rw [fa_Xarr1, ← h23]; push_cast; ring
  · intro mn j
    rw [FormsAuxArr.norm_shift]
    refine (hz (2 * mn.1) (2 * mn.2) (2 * j) (by omega) (by omega) (by omega)).trans (le_of_eq ?_)
    congr 1
    rw [fa_Xarr0, fa_Xarr1, fa_Xarr2]
    push_cast
    ring


/-- **Lemma.** The axis correction is `O(ε log(1/ε))`: it is `0` off the axes and the
constant `2ε(g(0) − green1(0) − log(L₂/(2L_T)))` on them; with `L₂ = L₃` and `g_s = 5m̃L_T²/π`,
`(L₂/L_T)² = 5/(2πε)` (`fcC_hrel`), so `|log(L₂/(2L_T))| ≤ ½|log(5/(8π))| + ½log(1/ε)`, and `log(1/ε) ≥ 1` because
`4L_T ≤ L₂` gives `ε ≤ 5/(32π)`. -/
theorem fcC_axis_bound : ∃ C : ℝ, ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ z : H, |hσAxis P z| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (|greenG0| + |green1 0|) / Real.log 2 + 1, fun P h23 hgs z => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 < Scales.ε P := div_pos P.gs_pos hLT
  obtain ⟨h1, h2, h3, -⟩ := fcC_log P.L2 P.LT (Scales.ε P) hLT P.L2_ge hε (fcC_hrel P h23 hgs)
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  set K := |greenG0| + |green1 0| with hK
  have hK0 : 0 ≤ K := by positivity
  have hℓ0 : 0 ≤ ℓ := hl2.le.trans h1
  have hlog : |Real.log (P.L2 / (2 * P.LT))| ≤ ℓ / 2 := by
    rw [abs_of_nonneg h2]; linarith
  have hKb : K ≤ K * ℓ / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left h1 hK0
  unfold hσAxis
  split_ifs
  · have e1 : |greenG0 - green1 0 - Real.log (P.L2 / (2 * P.LT))| ≤ K + ℓ / 2 := by
      have := abs_sub (greenG0 - green1 0) (Real.log (P.L2 / (2 * P.LT)))
      have := abs_sub greenG0 (green1 0)
      linarith
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.ε P)]
    have e2 : K * ℓ / Real.log 2 * Scales.ε P = (K / Real.log 2) * ℓ * Scales.ε P := by ring
    have : 2 * Scales.ε P * (K + ℓ / 2) ≤ (2 * (|greenG0| + |green1 0|) / Real.log 2 + 1) * Scales.ε P * ℓ := by
      have h3' : (2 * K / Real.log 2 + 1) * Scales.ε P * ℓ = 2 * (K * ℓ / Real.log 2) * Scales.ε P + Scales.ε P * ℓ := by
        field_simp
      rw [← hK, h3']
      nlinarith [mul_le_mul_of_nonneg_left hKb hε.le]
    calc _ ≤ 2 * Scales.ε P * (K + ℓ / 2) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ _ := this
  · simp only [abs_zero]
    have : 0 ≤ 2 * (|greenG0| + |green1 0|) / Real.log 2 + 1 := by positivity
    positivity

/-- `hσ` at a point whose arrays/charges are all at transverse distance `≥ L_T/8` (raw bound plus the axis
correction). -/
theorem fcC_hσ_bound {G g : E2 → ℝ} (hGP : GProps G g) (hG : green1 = G) (Cg : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : E2) (1 / 2), ‖iteratedFDeriv ℝ 0 g x‖ ≤ Cg) :
    ∃ C : ℝ, ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
      ∀ z : H, (∀ (a b c : ℤ), a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
        P.LT / 8 ≤ Real.sqrt ((P.L2 * z.y4 - P.L2 * a) ^ 2 + (P.L3 * z.y5 - P.L3 * b) ^ 2 +
          (P.LT * (z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a))) ^ 2)) →
      |hσ P z| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) := by
  obtain ⟨C₁, h₁⟩ := fcC_hσraw_bound hGP hG Cg hg
  obtain ⟨C₂, h₂⟩ := fcC_axis_bound
  refine ⟨C₁ + C₂, fun P h23 hgs z hz ↦ ?_⟩
  have a := h₁ P h23 hgs z hz
  have b := h₂ P h23 hgs z
  unfold hσ
  calc |hσraw P z + hσAxis P z| ≤ |hσraw P z| + |hσAxis P z| := abs_add_le _ _
    _ ≤ C₁ * Scales.ε P * Real.log (1 / Scales.ε P) + C₂ * Scales.ε P * Real.log (1 / Scales.ε P) :=
        add_le_add a b
    _ = (C₁ + C₂) * Scales.ε P * Real.log (1 / Scales.ε P) := by ring

end FcGlue

/-- **Lemma (the potentials lemma, (iii), at order 0).** On `{r ≥ r_c}`,
`|c_F − 1| ≤ C ε log(1/ε)` for the family (`FamilyScales`), uniformly in `N`; in
particular `|c_F − 1| ≤ 1/2` for large `N`.

Proof plan: `|h_F| ≤ C(g_s/r_F + ε log(1/ε))` (proof of the potentials lemma): base part from
`green1`'s expansion (`exists_periodic_green`: `log` plus bounded `g`), array part from
`arrayPot_regular` (near a charge) and `arrayPot_osc_decay` (`ρ ≥ L_T/2`); `g_s/r_c = 8ε`. -/
theorem cF_near_one {I : ℕ → ConstructionInput} (hI : FamilyScales I) :
    ∃ C : ℝ, ∀ N F (y : H), Scales.rc (I N).P ≤ rmin (I N).P.L2 (I N).P.L3 (I N).P.LT y →
      |cF (I N).P F y - 1| ≤ C * Scales.ε (I N).P * Real.log (1 / Scales.ε (I N).P) := by
  open FormsAuxGreen in
  obtain ⟨g, C0, h1, h2, h3, h4, h5, h6, h7⟩ := Classical.choose_spec exists_green_unit
  have hGP : GProps green1 g := ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨C, hC⟩ := fcC_hσ_bound hGP rfl C0 (fun x hx => h7 0 (by norm_num) x hx)
  refine ⟨4 * max C 0, ?_⟩
  intro N F y hy
  set P := (I N).P with hP
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hℓ : 0 ≤ Real.log (1 / Scales.ε P) := by
    have := (fcC_log P.L2 P.LT (Scales.ε P) P.LT_pos P.L2_ge hε
      (fcC_hrel P (hI.L2_eq_L3 N) (hI.gs_eq N))).1
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hb : 0 ≤ max C 0 * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
  have hterm : ∀ F' : Fam, |hF P F' y| ≤ max C 0 * Scales.ε P * Real.log (1 / Scales.ε P) := by
    intro F'
    unfold hF
    refine (hC P (hI.L2_eq_L3 N) (hI.gs_eq N) ((Phi F')⁻¹ y) ?_).trans ?_
    · intro a b c ha hb hc
      have hp : Fam.F0.par a b c := ⟨ha, hb, hc⟩
      have := (hy.trans (rmin_le_rPlane P.L2 P.L3 P.LT ⟨F', a, b, c, hp⟩ y))
      unfold Scales.rc at this
      unfold rPlane at this
      rw [Xpl_fst, Xpl_snd, Xpl_thd] at this
      exact this
    · have := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg hε.le hℓ)
      nlinarith
  have e : cF P F y - 1 = ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hF P F' y := by
    unfold cF; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun F' _ => hterm F')).trans ?_
  have hc : (((({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F).card : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast Finset.card_erase_le.trans Finset.card_le_four
  rw [nsmul_eq_mul]
  nlinarith

end Approx
end EinsteinSmallDiameter
