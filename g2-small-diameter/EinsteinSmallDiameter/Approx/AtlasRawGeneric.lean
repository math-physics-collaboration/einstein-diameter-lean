import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.AtlasRawGenericAux2

/-!
# Raw charts: generic lemmas

`RawChart D c₀ A x Φ raw` (defined in `AtlasFamilyDefs.lean`): the family chart `Φ` is `raw ∘ sqBall c₀` with `raw`
controlled with three derivatives on `B(0, 2c₀)`. Here: monotonicity in `A`, the "late members + finitely many
early members" combination, and the lemma `good_of_rawChart` (raw chart ⇒ the scale-atlas clauses on `B(0, c₀)`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `RawChart` is monotone in the constant. -/
theorem RawChart.mono {D : G2Datum} {c₀ A A' : ℝ} {x : D.M} {Φ raw : E7 → D.M} (h0 : 0 < A) (hA : A ≤ A')
    (h : RawChart D c₀ A x Φ raw) : RawChart D c₀ A' x Φ raw := by
  have hi : A'⁻¹ ≤ A⁻¹ := inv_anti₀ h0 hA
  refine ⟨h.eq, h.zero, h.smooth, h.isInvertible, h.c3, h.bound.trans (ENNReal.ofReal_le_ofReal hA),
    fun p hp => ⟨(h.pos p hp).1, fun v => (mul_le_mul_of_nonneg_right hi (by positivity)).trans
      ((h.pos p hp).2 v)⟩, h.rho⟩

/-- **Late members plus finitely many early members**: a property `P k A`, monotone in `A > 0`, that holds with
one constant for all `k ≥ K₀` and with some constant for every single `k`, holds with one constant for all `k`. Used for
the raw-chart lemmas: the perturbation argument (`φ_app − φ_prod` or `φ_app − φ_add` small) needs `err ≤ e₀`, which holds
only for `k ≥ K₀` (`err = Cε log(1/ε) → 0`); each early member has its own constant by compactness. -/
theorem uniform_of_late_member {P : ℕ → ℝ → Prop} (hmono : ∀ k A A', 0 < A → A ≤ A' → P k A → P k A')
    (hlate : ∃ A K₀, 0 < A ∧ ∀ k, K₀ ≤ k → P k A) (hmem : ∀ k, ∃ A, 0 < A ∧ P k A) :
    ∃ A, 0 < A ∧ ∀ k, P k A := by
  obtain ⟨A, K₀, hA, hl⟩ := hlate
  choose B hB0 hB using hmem
  have hs : 0 ≤ ∑ j ∈ Finset.range K₀, B j := Finset.sum_nonneg fun j _ => (hB0 j).le
  refine ⟨A + ∑ j ∈ Finset.range K₀, B j, by linarith, fun k => ?_⟩
  by_cases hk : K₀ ≤ k
  · exact hmono k A _ hA (by linarith) (hl k hk)
  · replace hk := not_le.1 hk
    have : B k ≤ ∑ j ∈ Finset.range K₀, B j :=
      Finset.single_le_sum (fun j _ => (hB0 j).le) (Finset.mem_range.2 hk)
    exact hmono k (B k) _ (hB0 k) (by linarith) (hB k)

/-- The Hölder exponent of the application is at most `1`. -/
theorem alpha0_le_one : α₀ ≤ 1 := by
  unfold α₀
  rw [one_div]
  exact inv_le_one_of_one_le₀ (by norm_num)

/-- **Lemma G1 (generic).** A raw chart gives the scale-atlas clauses on `B(0, c₀)`, with a constant depending only
on `(c₀, A)` (`α ≤ 1`).
Proof plan: `smooth`: `Φ = raw ∘ sqBall c₀` and `‖sqBall c₀ v‖ ≤ (3/2)c₀ < 2c₀` (`AtlasCptAux1.acpt_sqBall_norm_le`),
`sqBall` smooth (`acpt_sqBall_contDiff`), so `ContMDiffOn.comp_contMDiff`. On the open ball `B(0, c₀)` the squash is the
identity (`acpt_sqBall_eq`), hence `Φ =ᶠ raw` near every point of it and `mfderiv`, `chartReading` agree there
(`Filter.EventuallyEq.mfderiv_eq`): `zero`, `isInvertible`, `rho_compare` restrict from `B(0, 2c₀)`. `form_bound`: the
`C^{2,α}` norm on `B(0, c₀)` is bounded by the `C³` norm on `B(0, 2c₀)` (the Hölder quotient of `D²` by the mean value
inequality on the convex ball: `|D²f(p) − D²f(q)| ≤ sup|D³f|·|p − q| ≤ sup|D³f|(2c₀)^{1−α}|p − q|^α`; the definition is in
`Existence/Data.lean`, `holderENormOn`). `metric_equiv`: lower bound from `pos`; upper bound from `‖ω‖ ≤ A`
(`AtlasPartsAux5.apa5_frame_upper`-type: the metric of a positive 3-form is bounded by a power of its norm). -/
theorem good_of_rawChart (c₀ A : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (D : G2Datum) (x : D.M) (Φ raw : E7 → D.M),
      RawChart D c₀ A x Φ raw → GoodScaleChart D c₀ C₀ α x Φ := by
  exact good_of_rawChart' c₀ A α hα hc hc1 hA

end Approx
end EinsteinSmallDiameter
