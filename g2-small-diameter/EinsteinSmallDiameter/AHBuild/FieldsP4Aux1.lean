import EinsteinSmallDiameter.AHBuild.Metric
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.Spectral

/-!
# Fields, lemma P4 (`param_surj`): every principal point is `param z`

Stated for an arbitrary map `P : C2 → AHY` that agrees with `paramE4` on `{|z|² > π}` and an arbitrary
function `r` equal to `rOfMu ∘ muOfS ∘ Sinv` (the definitions `paramY`, `rY` live in `Fields.lean`,
which this file must not import). Route: `S = Sinv y = Q Λ(√μ) Qᵀ` (G-spec), `μ > 0` because
`rOfMu 0 = π`, `t := rOfMu μ > π`, `z` with `|z|² = t`, `R(z) = Q` (G-spec (ii')), `k₁(t) = √μ`
(G-landen `k1OfT_rOfMu`), so `PhiZ z = S` and `stereo S = y`.
-/

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.FieldsP4Aux1

/-- `x³ − x/2 > −1/(3√6)` for `x > 1/√6`. -/
theorem cubic_gt {x : ℝ} (hx : 1 / Real.sqrt 6 < x) : -1 / (3 * Real.sqrt 6) < x ^ 3 - x / 2 := by
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := 1 / Real.sqrt 6 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 6 := by
    rw [hsdef, div_pow, hs]; norm_num
  have hb : -1 / (3 * Real.sqrt 6) = -(2 * s ^ 3) := by
    rw [hsdef]; field_simp; nlinarith [hs]
  rw [hb]
  have : x ^ 3 - x / 2 + 2 * s ^ 3 = (x - s) ^ 2 * (x + 2 * s) := by
    have : x / 2 = 3 * s ^ 2 * x := by rw [hs2]; ring
    rw [this]; ring
  have hp : 0 < (x - s) ^ 2 * (x + 2 * s) := by
    apply mul_pos
    · exact pow_pos (by linarith) 2
    · linarith
  linarith

/-- A point of `Yset` has `det (Sinv y) > −1/(3√6)`. -/
theorem mdet_gt_of_mem {y : E4} (hy : y ∈ Yset) : -1 / (3 * Real.sqrt 6) < mdet (Sinv y) := hy

/-- On `Yset`, `μ > 0` as soon as `rOfMu μ > π`. -/
theorem muOfS_pos_of_pi_lt {S : M3} (h0 : 0 ≤ muOfS S) (hr : Real.pi < rOfMu (muOfS S)) :
    0 < muOfS S := by
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, rOfMu_zero] at hr
    exact lt_irrefl _ hr

/-- **P4 in `E4`.** Every `y ∈ Yset` with `rOfMu (μ (Sinv y)) > π` is `paramE4 z` for some `|z|² > π`. -/
theorem paramE4_surj {y : E4} (hy : y ∈ Yset) (hr : Real.pi < rOfMu (muOfS (Sinv y))) :
    ∃ z, Real.pi < sqNorm z ∧ paramE4 z = y := by
  have hon := onS4_Sinv y
  have hdet := mdet_gt_of_mem hy
  obtain ⟨Q, hQ⟩ := spec_exists_SO3 hon.1 hon.2.1 hon.2.2 hdet
  obtain ⟨hμ0, hμ1⟩ := spec_muOfS_mem hon.1 hon.2.1 hon.2.2 hdet
  have hμpos := muOfS_pos_of_pi_lt hμ0 hr
  obtain ⟨z, hz, hRz⟩ := spec_exists_RzM Q (lt_trans Real.pi_pos hr)
  have hzpi : Real.pi < sqNorm z := by rw [hz]; exact hr
  refine ⟨z, hzpi, ?_⟩
  have hPhi : PhiZ z = Sinv y := by
    unfold PhiZ
    rw [hz, k1OfT_rOfMu hμpos hμ1, hRz]
    exact hQ.symm
  unfold paramE4
  rw [hPhi]
  exact stereo_Sinv y

/-- **P4** for any `P` agreeing with `paramE4` on `{|z|² > π}` and `r = rOfMu ∘ muOfS ∘ Sinv`. -/
theorem param_surj_of (P : C2 → AHY) (r : AHY → ℝ)
    (hP : ∀ z, Real.pi < sqNorm z → toE4 (P z) = paramE4 z)
    (hr : ∀ y, r y = rOfMu (muOfS (Sinv (toE4 y)))) (y : AHY) (hy : Real.pi < r y) :
    ∃ z, Real.pi < sqNorm z ∧ P z = y := by
  rw [hr] at hy
  obtain ⟨z, hz, hzy⟩ := paramE4_surj (show ↥Yset from y).2 hy
  refine ⟨z, hz, ?_⟩
  have h : toE4 (P z) = toE4 y := by rw [hP z hz]; exact hzy
  exact Subtype.ext h

end EinsteinSmallDiameter.AHBuild.FieldsP4Aux1
