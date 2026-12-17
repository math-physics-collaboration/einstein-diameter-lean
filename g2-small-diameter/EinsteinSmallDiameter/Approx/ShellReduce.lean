import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Approx.ShellReduceAux6
import EinsteinSmallDiameter.Approx.ShellReduceAux8
import EinsteinSmallDiameter.Approx.ShellReduceDefs
import EinsteinSmallDiameter.Approx.PointRefLeaves
import EinsteinSmallDiameter.Approx.ExtGammaReduce

/-!
# Reductions of the shell lemmas to one flat transfer lemma (matching lemma, core-structure lemma, potentials lemma (iii), radial gauge lemma, external-part lemma)

`CoreChartSmall` (and the clauses `close3`, `shell_torsion3`) quantify over ARBITRARY admissible charts `Φ : ℝ⁷ → CoreCover`.
The lemmas `phi1_small`, `aCore_small`, `matching_triple`, `exists_extGamma` are reduced
here to bounds in *reference readings*:

* `PointRef φr om Φ s A₀ e j` — around every point `p` of the unit ball, the two readings `s⁻³Φ^*φr`, `s⁻ᵏΦ^*om` are,
  on an open neighbourhood `U ∋ p` (of ANY size), the pull-backs by one smooth `τ : U → B₁` of reference readings `ω₂`
  (positive, `C³`-bounded by `A₀`, metric `≥ A₀⁻¹`) and `ωo` (`C^j`-bounded by `e`);
* `isometry_transfer'` (flat): the open-set isometry transfer (the bounds
  `‖D^jτ‖ ≤ C(A)`, `j ≤ 4`, are POINTWISE consequences of the isometry equation, so no ball of controlled size is needed);
* `ccs_of_pointRef` (flat): `PointRef` + the admissibility of `Φ` give `‖s⁻ᵏΦ^*om‖_{C^j(B₁)} ≤ K(A, A₀)·e`
  for `j ≤ 3` (chain rule with `D^{≤4}τ`; `j ≤ 3` is forced: the reading of `φ_prod` controls `Φ` only through `D⁴Φ`);
* per lemma, a reference statement (`*_pointRef`), whose proof is geometry in explicit coordinates: on the end of `Y`,
  the unwrapped Taub–NUT coordinates `W = ℝ³ × {x ∈ ℝ³ : |x| > R₁} × ℝ` (`(n, x, ψ̃)`, a covering of the end through
  `endMap` and the Hopf map), where the reference charts are AFFINE at scale `s` and the bounds are coordinate bounds
  `|∂^i om^W| ≤ e·ρ^{−i}`; on the compact part `{r_Y ≤ 4R₁}`, a finite atlas of `Y` dilated by `g_s`.
  The local factorization `Φ = Ψ_ref ∘ τ` near `p` only needs a local inverse of the local diffeomorphism
  `(n, w) ↦ (n, endMap(Hopf w))` — no covering or path-lifting argument.

Why the reference forms live on `W` (not on `CoreCover`): `CoreCover` is truncated at `g_s r_Y = r₁ = 2r_c`, exactly the
upper end of the regions of `CoreChartSmall`; a reference chart of size `≍ ρ` around a point near `r₁` does not fit in
`CoreCover`, but all the forms involved extend to `W` (`φ_prod`, `φ₁`, `a_Fλ¹²³`, `φ_prod^TN` are pull-backs from
`ℝ³ × Y`; `ω = ν^*φ_add` is `lift^*φ_add` with `NearPlaneData'.lift`, defined for all `(n, z)` of the end).

With this split, `ExtGammaSpec` and `ShellData.Γ_small` ask three (not
four) scaled derivatives of `Γ`, plus three of `dΓ` (`ShellData.dΓ_small`); `CoreChartSmall`, `close3`,
`shell_torsion3` assume the scaled reading of `φ_prod` POSITIVE (without it they are false).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

section Flat

variable {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]

-- `PointRef` and `CoreAdm` are defined in `ShellReduceDefs.lean`.

/-- **Lemma (flat; the chart-transfer lemma, open-set form).** Two `C³` readings `ω₁, ω₂` on the unit ball,
positive, `C³`-bounded by `A`, metric `≥ A⁻¹`, and a smooth `τ` from an open `U ⊆ B₁` into `B₁` with `τ^*ω₂ = ω₁` on
`U`: then `‖D^jτ‖ ≤ C(A)` on `U` for `1 ≤ j ≤ 4`.
Proof plan (pointwise; `τ` is not needed on the whole ball): `Dτ` is an isometry
`g_{ω₁} → g_{ω₂}` (`IsPositive`, `frame`; `g_ω(v,v) = ‖frame ω v‖²`), so `‖Dτ‖² ≤ ‖g_{ω₁}‖‖g_{ω₂}⁻¹‖ ≤ A·A⁴`
(`AtlasPartsAux5.apa5_frame_upper` for the upper metric bound from `‖ω‖ ≤ A`); the metric is a smooth function of the
positive form on the compact admissible set (`isCompact_admissible`, `contDiffOn_Theta`-type smoothness of `frame`
through `Θ`), so its first three derivatives are `≤ C(A)`; the isometry equation `D²τ = Γ₂(τ)(Dτ, Dτ) − Dτ∘Γ₁`
(Christoffel symbols, which are first derivatives of the metrics) gives `D²τ`, and differentiating it twice gives
`D³τ`, `D⁴τ` (Faà di Bruno with `D^{≤3}` of the metrics). -/
theorem isometry_transfer' (A : ℝ) : ∃ C : ℝ, ∀ (U : Set E7) (ω₁ ω₂ : E7 → Alt 3) (τ : E7 → E7),
    IsOpen U → U ⊆ ball 0 1 → ContDiffOn ℝ 3 ω₁ (ball 0 1) → ContDiffOn ℝ 3 ω₂ (ball 0 1) →
    holderENormOn 3 0 (ball 0 1) ω₁ ≤ ENNReal.ofReal A →
    holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A →
    (∀ p ∈ ball (0 : E7) 1, IsPositive (ω₁ p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₁ p) v‖ ^ 2) →
    (∀ p ∈ ball (0 : E7) 1, IsPositive (ω₂ p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ p) v‖ ^ 2) →
    ContDiffOn ℝ ∞ τ U → Set.MapsTo τ U (ball 0 1) →
    (∀ p ∈ U, pullAlt (fderiv ℝ τ p) (ω₂ (τ p)) = ω₁ p) →
    ∀ j, 1 ≤ j → j ≤ 4 → ∀ p ∈ U, ‖iteratedFDeriv ℝ j τ p‖ ≤ C :=
  ShellReduceAux6.isometry_transfer_main A

/-- **Lemma (flat).** From pointwise reference readings, the chart bound: if the scaled reading of `φr`
through `Φ` is positive, `C³`-bounded by `A` with metric `≥ A⁻¹` on the unit ball, and `PointRef φr om Φ s A₀ e j`
holds with `j ≤ 3`, then `‖s⁻ᵏΦ^*om‖_{C^j(B₁)} ≤ K·e`, `K = K(A, A₀, k, j)`.
Proof plan: at each `p ∈ B₁` take `U, τ, ω₂, ωo` of `PointRef`; shrink `U` to `U ∩ B₁` (open); `isometry_transfer'`
with constant `max A A₀` gives `‖D^iτ‖ ≤ C` on `U ∩ B₁` for `i ≤ 4`; on `U` the reading of `om` is
`y ↦ pullAlt (Dτ y) (ωo (τ y))`, whose derivatives of order `≤ j ≤ 3` at `p` are polynomials in `D^{≤j+1}τ(p)` and
`D^{≤j}ωo(τ p)` (Faà di Bruno; `ContinuousAlternatingMap.compContinuousLinearMap` is multilinear in the map), hence
`≤ K e` (the derivatives of `ωo` are bounded by its `holderENormOn`, Tau Ceti `HolderBall`/`norm_iteratedFDeriv_le`-type
lemmas); finally `holderENormOn j 0` on the ball is controlled by the sup of the pointwise derivative norms (the
order-`0` Hölder seminorm of `D^j` is at most twice its sup). The derivatives at `p` are local, so the size of `U` is
irrelevant. `0 ≤ e` is needed for the trivial cases. -/
theorem ccs_of_pointRef (A A₀ : ℝ) (k j : ℕ) (hj : j ≤ 3) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (X : Type) [TopologicalSpace X] [ChartedSpace E7 X]
      (φr : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ 3) (om : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k)
      (Φ : E7 → X) (s e : ℝ), 0 < s → 0 ≤ e →
      holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ φr p) ≤ ENNReal.ofReal A →
      (∀ p ∈ ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ φr p) v‖ ^ 2) →
      (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ φr p)) →
      PointRef φr om Φ s A₀ e j →
      holderENormOn j 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (Kc * e) :=
  ShellReduceAux8.ccs_main A A₀ k j hj

end Flat

/-! ### Admissible charts of the core cover and the transfer to `CoreChartSmall` -/

/-- The transfer constant as a function of `A` (from `ccs_of_pointRef`). -/
theorem ccs_const (A₀ : ℝ → ℝ) (k j : ℕ) (hj : j ≤ 3) :
    ∃ Kc : ℝ → ℝ, ∀ A, 0 ≤ Kc A ∧ ∀ (I : ConstructionInput)
      (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k)
      (Φ : E7 → CoreCover I.P I.AH) (s e : ℝ), 0 < s → 0 ≤ e →
      holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤ ENNReal.ofReal A →
      (∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
      (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
      PointRef (phiProd I.P I.AH) om Φ s (A₀ A) e j →
      holderENormOn j 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (Kc A * e) := by
  choose Kc hKc0 hKc using fun A ↦ ccs_of_pointRef A (A₀ A) k j hj
  exact ⟨Kc, fun A ↦ ⟨hKc0 A, fun I om Φ s e hs he h1 h2 h3 h4 ↦
    hKc A (CoreCover I.P I.AH) (phiProd I.P I.AH) om Φ s e hs he h1 h2 h3 h4⟩⟩


/-- `CoreChartSmall` from pointwise reference readings in every admissible chart. -/
theorem ccs_of_ref (I : ConstructionInput) {lo hi : ℝ} {k : ℕ}
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (j : ℕ) (hj : j ≤ 3) {e : ℝ} (he : 0 ≤ e)
    (A₀ : ℝ → ℝ) (href : ∀ Φ s A, CoreAdm I lo hi Φ s A → PointRef (phiProd I.P I.AH) om Φ s (A₀ A) e j) :
    ∃ Kc : ℝ → ℝ, (∀ A, 0 ≤ Kc A) ∧ CoreChartSmall I Kc lo hi om j e := by
  obtain ⟨Kc, hKc⟩ := ccs_const A₀ k j hj
  refine ⟨Kc, fun A ↦ (hKc A).1, ?_⟩
  intro Φ s A hs hΦ hr hA1 hA2 hP
  exact (hKc A).2 I om Φ s e hs he hA1 hA2 hP (href Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩)

/-- **Lemma.** `ε log(1/ε) ≥ 0` along the family (`FamilyScales`: `ε = 3/(2π(N+N₁)) < 1`). -/
theorem fam_epsLog_nonneg {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hL2 := P.L2_ge
  have hL3 := P.L3_ge
  have heq := hI.L2_eq_L3 N
  have hgs := hI.gs_eq N
  have h0 : 0 < Scales.ε P := div_pos P.gs_pos hLT
  have hpi := Real.pi_gt_three
  have hε : Scales.ε P ≤ 1 := by
    unfold Scales.ε
    rw [div_le_one hLT, hgs]
    unfold Scales.mt
    rw [← heq]
    have hL2p : 0 < P.L2 := by linarith
    rw [show 5 * (P.LT / (2 * P.L2 * P.L2)) * P.LT ^ 2 / Real.pi = 5 * P.LT ^ 3 / (2 * P.L2 ^ 2 * Real.pi) by
      field_simp]
    rw [div_le_iff₀ (by positivity)]
    have h16 : P.LT ^ 2 ≤ P.L2 ^ 2 / 16 := by nlinarith
    have h3 : 0 < P.LT * Real.pi := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h16 h3.le, mul_pos (pow_pos hLT 3) (sub_pos.2 hpi)]
  refine mul_nonneg h0.le (Real.log_nonneg ?_)
  rw [le_div_iff₀ h0]; linarith

theorem sr_eps_nonneg (I : ConstructionInput) : 0 ≤ Scales.ε I.P :=
  div_nonneg I.P.gs_pos.le I.P.LT_pos.le

theorem sr_rc_pos (I : ConstructionInput) : 0 < Scales.rc I.P := by
  unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)

/-! ### The four shell lemmas -/

/-- **Lemma (growth of the core structure with derivatives, reference form).** In every admissible chart of the
region `{g_s r_Y ≤ 2r_c}`, the readings of `φ_prod` and of `m̃φ₁` are pointwise reference readings with bound `Cε`.
Proof plan: compact part (`r_Y ≤ 4R₁`): a finite atlas of `{r_Y ≤ 8R₁}` of `Y = Yc` (fixed by `hY`), dilated by `g_s` in
`Y` and by `Λ⁻¹ = diag(L_T, L₂, L₃)⁻¹` (times `s`) in `ℝ³`, is a reference chart at scale `s ≤ C g_s`; `τ` = local
inverse of the reference chart composed with `Φ` (local diffeomorphism at `0`); `|φ₁| ≤ C(g_s + r)` with derivatives
(`phi1Of_norm`, smoothness `phi1Of_smooth`) and `m̃(g_s + r) ≤ 3m̃r_c = (3π/40)ε`. End (`r_Y ≥ 2R₁`): the unwrapped
Taub–NUT coordinates `W` (module docstring), affine reference charts at scale `s`, `|∂^iφ₁^W| ≤ C(g_s + r)ρ^{−i}` from
`r^j|∇^jξ| ≤ Cr` (`endMap_rot`, `metric_close`, `triple_close`, `CoreCorrectionAux.xi_growth`). -/
theorem phi1_pointRef {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C : ℝ) (A₀ : ℝ → ℝ), 0 ≤ C ∧ ∀ N (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdm (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A →
      PointRef (phiProd (Is N).P (Is N).AH)
        (fun q ↦ (Scales.mt (Is N).P • atPoint (phi1 (Is N).AH (Is N).P) q : Alt 3)) Φ s (A₀ A)
        (C * Scales.ε (Is N).P) 3 := phi1_pointRef_of_leaf hI hY

/-- **`phi1_small`** (from `phi1_pointRef`, `ccs_of_ref`). -/
theorem phi1_small' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    Phi1SmallSpec Is := by
  obtain ⟨C, A₀, hC, h⟩ := phi1_pointRef hI hY
  obtain ⟨Kc, hKc⟩ := ccs_const A₀ 3 3 le_rfl
  refine ⟨C, Kc, fun N ↦ ?_⟩
  intro Φ s A hs hΦ hr hA1 hA2 hP
  exact (hKc A).2 (Is N) _ Φ s _ hs (mul_nonneg hC (sr_eps_nonneg _)) hA1 hA2 hP
    (h N Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩)

/-- **Lemma (the potentials lemma, (iii), along the plane, reference form).** Reference readings of
`a_Fλ¹²³` on `{g_s r_Y ≤ 2r_c}` with bound `Cε log(1/ε)`.
Proof plan: `a_F` depends on `n ∈ ℝ³` only; `|a_F| ≤ Cε log(1/ε)` (`cF_near_one` at the base plane, which is at
distance `≥ L_T/4` from the planes of the other families) and `|∂^j_λ a_F| ≤ CεL_T^{−j}` (`bt_cF_bound`-type bounds of
the potentials of the other families, `aCore_smooth`); in the reference charts the `ℝ³`-directions are scaled by
`s ≤ max(g_s, r) ≤ L_T/4`, so `s^j|∂^j a_F| ≤ Cε`; `λ¹²³ = L_TL₂L₃dn¹²³` reads as a constant form. Same reference charts
as `phi1_pointRef`. -/
theorem aCore_pointRef {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C : ℝ) (A₀ : ℝ → ℝ), 0 ≤ C ∧ ∀ N (F : Fam) (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdm (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A →
      PointRef (phiProd (Is N).P (Is N).AH)
        (fun q ↦ (aCore (Is N) F q • w12 (lam (Is N).P (Is N).AH 0 q)
          (w11 (lam (Is N).P (Is N).AH 1 q) (lam (Is N).P (Is N).AH 2 q)) : Alt 3)) Φ s (A₀ A)
        (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 := aCore_pointRef_of_leaf hI hY

/-- **`aCore_small`** (from `aCore_pointRef`). -/
theorem aCore_small' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ACoreSmallSpec Is := by
  obtain ⟨C, A₀, hC, h⟩ := aCore_pointRef hI hY
  obtain ⟨Kc, hKc⟩ := ccs_const A₀ 3 3 le_rfl
  refine ⟨C, Kc, fun N F ↦ ?_⟩
  intro Φ s A hs hΦ hr hA1 hA2 hP
  have he : 0 ≤ C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
    rw [mul_assoc]; exact mul_nonneg hC (fam_epsLog_nonneg hI N)
  exact (hKc A).2 (Is N) _ Φ s _ hs he hA1 hA2 hP (h N F Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩)

/-- **Lemma (the matching lemma, `Y`-side, reference form).** On the shell `[r_c/2, 2r_c]`, for `N ≥ N₀`,
reference readings of `φ_prod − φ_prod^TN = Σλⁱ∧g_s²(Wᵢ − Wᵢ^TN)` with bound `|τ₀|r_cε`.
Proof plan: at `g_s r_Y ∈ [r_c/2, 2r_c]`, `r_Y ≥ 1/(16ε) > 2R₁`; end reference charts (affine in `W` at scale `s`,
`φ_prod^W` is `C³`-close to the explicit Taub–NUT product, so `A₀` is uniform); `triple_close` gives
`|∂^k(W − W^TN)| ≤ C_k e^{−c|z|²}` in `z`, hence in `W`-coordinates `≤ poly(|x|)e^{−c|x|}`; at scale `s ≤ ρ` the reading is
`≤ poly(1/ε)e^{−c/(16ε)} ≤ (π/20)ε² = |τ₀|r_cε` for `N ≥ N₀`. -/
theorem matching_pointRef {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (N₀ : ℝ) (A₀ : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdm (Is N) (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P) Φ s A →
      PointRef (phiProd (Is N).P (Is N).AH)
        (fun q ↦ (atPoint (phiProd (Is N).P (Is N).AH) q - atPoint (phiProdTN (Is N).P (Is N).AH WT) q : Alt 3))
        Φ s (A₀ A) (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) 3 := matching_pointRef_of_leaf hI hY

/-- **`matching_triple`** (from `matching_pointRef`). -/
theorem matching_triple' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    MatchingSpec Is := by
  obtain ⟨N₀, A₀, h⟩ := matching_pointRef hI hY
  obtain ⟨Kc, hKc⟩ := ccs_const A₀ 3 3 le_rfl
  refine ⟨N₀, Kc, fun N hN WT hWT ↦ ?_⟩
  intro Φ s A hs hΦ hr hA1 hA2 hP
  have he : 0 ≤ |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (sr_rc_pos _).le) (sr_eps_nonneg _)
  exact (hKc A).2 (Is N) _ Φ s _ hs he hA1 hA2 hP (h N hN WT hWT Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩)

/-- **Lemma (the bundle side: the radial gauge lemma, the splitting, the external-part lemma, the `O(m̃)` cancellation of the matching lemma,
radial homotopy; reference form).** For `N ≥ N₀`, every family `F` and every `ω` with `LiftsPhiAdd`, a smooth invariant
2-form `Γ` on the core cover whose readings in the admissible charts of the shell `[r_c/2, 2r_c]` are reference
readings: `Γ` with bound `r_c·err`, `dΓ` with bound `err`, `ω − φ_core^TN − dΓ` with bound `|τ₀|r_c·err`,
`err = Cε log(1/ε)` (three scaled derivatives each).
**End-coordinate split (see `Approx/EndModel.lean`):** in `W`
(`(n, x, ψ̃)`, `X = g_s x`): (a) `θ_lin = m̃(−5X⁶λ¹ + 3X⁴λ² − 3X⁵λ³)`, the coframe of the product-frame lemma
(`e¹ = λ¹ − 2m̃X⁴dX⁵`, `e⁶ = dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`, `e² = λ²`, `e³ = λ³`, `e⁴ = dX⁴`, `e⁵ = dX⁵`), `V = 1 − 2g_s/|X|`,
`θ_A = g_sθ_model + θ_lin`, `φ_A = θ_A∧J₀ + e¹²³ + V(e¹⁴⁵ + e³⁴⁶ + e²⁵⁶)`, `K` = radial homotopy in `X`;
(b) `gauge8`: `A_F = K(dA_F)` (`A_radial`, `lift_sigma`), `|∂^k(A_F − θ_lin)| ≤ Cm̃L_T^{1−k}` from `curvF` in the product
chart (`HasPaperCurvature`, `curvF_productMonopole'`); (c) `ext`: `φ_ext := lift^*φ_add − φ_A`,
`|∂^kφ_ext| ≤ Cε log(1/ε)L_T^{−k}`, `|∂^k dφ_ext| ≤ Cm̃ε log(1/ε)L_T^{−k}` (exact `O(m̃)` cancellation),
`ι₀^*φ_ext = a_Fλ¹²³`; `Γ_ext := Kφ_ext`; (d) `matchA`: explicit `γ_A` with
`φ_A − φ_prod^TN − m̃φ₁ − dγ_A = O(m̃g_s + m̃²r²)` (exact on Taub–NUT) and `φ₁ − φ₁^TN` exponentially small;
(e) `Γ := γ_A + Γ_ext`, descended to `CoreCover` by `Q₈` and `coreGroup` invariance; the three reference bounds are
coordinate bounds in `W`. Scale check: `|γ_A| ≲ m̃r² ≲ εr`, `|Γ_ext| ≲ rε log`; `|dΓ| ≲ ε log`. -/
theorem extGamma_pointRef {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (A₀ : ℝ → ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (F : Fam) (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 3),
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om →
      ∃ Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 2,
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ ∧
        (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7)
            (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') Γ) q = atPoint Γ q) ∧
        ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
          CoreAdm (Is N) (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P) Φ s A →
          PointRef (phiProd (Is N).P (Is N).AH) Γ Φ s (A₀ A)
            (Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 ∧
          PointRef (phiProd (Is N).P (Is N).AH) (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) Φ s (A₀ A)
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 ∧
          PointRef (phiProd (Is N).P (Is N).AH)
            (fun q ↦ (atPoint om q - atPoint (phiCoreTN (Is N) WT F) q -
              atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3)) Φ s (A₀ A)
            (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
              (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 :=
  extGamma_pointRef_of_leaf hI hF hY

/-- **`exists_extGamma`** (`ExtGammaSpec`; from `extGamma_pointRef`). -/
theorem exists_extGamma' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) : ExtGammaSpec Is := by
  obtain ⟨C, N₀, A₀, hC, h⟩ := extGamma_pointRef hI hF hY
  obtain ⟨K2, hK2⟩ := ccs_const A₀ 2 3 le_rfl
  obtain ⟨K3, hK3⟩ := ccs_const A₀ 3 3 le_rfl
  refine ⟨C, N₀, fun A ↦ K2 A + K3 A, fun N hN WT hWT F om hom ↦ ?_⟩
  obtain ⟨Γ, hΓs, hΓi, hΓ⟩ := h N hN WT hWT F om hom
  have hE : 0 ≤ C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
    rw [mul_assoc]; exact mul_nonneg hC (fam_epsLog_nonneg hI N)
  have mono : ∀ (a b e : ℝ), 0 ≤ b → 0 ≤ e → ENNReal.ofReal (a * e) ≤ ENNReal.ofReal ((a + b) * e) :=
    fun a b e hb he ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) he)
  have mono' : ∀ (a b e : ℝ), 0 ≤ a → 0 ≤ e → ENNReal.ofReal (b * e) ≤ ENNReal.ofReal ((a + b) * e) :=
    fun a b e ha he ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) he)
  refine ⟨Γ, hΓs, hΓi, ?_, ?_, ?_⟩
  · intro Φ s A hs hΦ hr hA1 hA2 hP
    have he : 0 ≤ Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :=
      mul_nonneg (sr_rc_pos _).le hE
    exact ((hK2 A).2 (Is N) _ Φ s _ hs he hA1 hA2 hP
      (hΓ Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩).1).trans (mono _ _ _ (hK3 A).1 he)
  · intro Φ s A hs hΦ hr hA1 hA2 hP
    exact ((hK3 A).2 (Is N) _ Φ s _ hs hE hA1 hA2 hP
      (hΓ Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩).2.1).trans (mono' _ _ _ (hK2 A).1 hE)
  · intro Φ s A hs hΦ hr hA1 hA2 hP
    have he : 0 ≤ |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
        (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (sr_rc_pos _).le) hE
    exact ((hK3 A).2 (Is N) _ Φ s _ hs he hA1 hA2 hP
      (hΓ Φ s A ⟨hs, hΦ, hr, hA1, hA2, hP⟩).2.2).trans (mono' _ _ _ (hK2 A).1 he)

/-- **`exists_shellData` with the fixed-`AH` hypothesis** (from `shellData_of_pieces` and the lemmas). -/
theorem exists_shellData'' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (K : ℝ → ℝ), ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) :=
  shellData_of_pieces hI hF hY (fun N F ↦ exists_phiAddCore hI hF N F) (fun N ↦ exists_WTNY (Is N).AH)
    (matching_triple' hI hY) (exists_extGamma' hI hF hY) (phi1_small' hI hY) (aCore_small' hI hY)
    (fun N ↦ phiProd_smooth _ _) (fun N g q ↦ phiProd_inv _ _ g q) (fun N F ↦ aCore_smooth hI N F)
    (fun N F g q ↦ aCore_inv hI N F g q)

end Approx
end EinsteinSmallDiameter
