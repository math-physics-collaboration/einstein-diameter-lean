import EinsteinSmallDiameter.AHBuild.Metric
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.MuSmooth
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.FieldsPAux1

/-!
# Fields, lemma F9: properness of the radial function

The sublevel sets `{y ∈ Yset : r y ≤ R}` lie in the compact set `stereo '' {S ∈ S⁴ : det S ≥ d_R}`, which is
contained in `Yset`. Statement in terms of `E4` (the definitions `rY`, `AHY` are in `Fields.lean`).

Argument: `rOfMu → ∞` as `μ → 1⁻` (G-landen), so `r ≤ R` forces `μ ≤ μ_R < 1`; then `λ₁² = 2/3 − μ/2 ≥ 2/3 − μ_R/2`,
and `x ↦ x³ − x/2` is increasing on `x > 1/√6`, so `det S ≥ d_R > −1/(3√6)`.
-/

open Filter Topology
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.FieldsF9Aux1

/-- Monotonicity of `x ↦ x³ − x/2` for `x > 1/√6`. -/
theorem cubic_mono {x l : ℝ} (hx : 1 / Real.sqrt 6 < x) (hxl : x ≤ l) :
    x ^ 3 - x / 2 ≤ l ^ 3 - l / 2 := by
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := 1 / Real.sqrt 6 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 6 := by
    rw [hsdef, div_pow, hs]; norm_num
  have hl : s < l := lt_of_lt_of_le hx hxl
  have h1 : 1 / 2 < x ^ 2 + x * l + l ^ 2 := by nlinarith
  have : l ^ 3 - l / 2 - (x ^ 3 - x / 2) = (l - x) * (x ^ 2 + x * l + l ^ 2 - 1 / 2) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr h1.le)]

/-- The determinant bound for a sublevel set of `rOfMu`. -/
theorem exists_det_bound (R : ℝ) :
    ∃ d : ℝ, -1 / (3 * Real.sqrt 6) < d ∧ ∀ S : M3, OnS4 S → -1 / (3 * Real.sqrt 6) < mdet S →
      rOfMu (muOfS S) ≤ R → d ≤ mdet S := by
  have hev : ∀ᶠ μ in 𝓝[<] (1 : ℝ), R < rOfMu μ := rOfMu_tendsto_one.eventually (eventually_gt_atTop R)
  obtain ⟨l, hl1, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  have hl1' : l < 1 := hl1
  set m := max l 0 with hm
  have hm1 : m < 1 := max_lt hl1' one_pos
  have hm0 : 0 ≤ m := le_max_right _ _
  set x := lamTop m with hxdef
  have hx2 : x ^ 2 = 2 / 3 - m / 2 := by
    unfold lamTop at hxdef
    rw [hxdef]
    exact Real.sq_sqrt (by linarith)
  have hxpos : 0 ≤ x := Real.sqrt_nonneg _
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsx : 1 / Real.sqrt 6 < x := by
    have hs0 : 0 < 1 / Real.sqrt 6 := by positivity
    have hs2 : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by rw [div_pow, hs]; norm_num
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨x ^ 3 - x / 2, FieldsPAux1.cubic_gt hsx, ?_⟩
  intro S hS hd hr
  have hμ1 : muOfS S < 1 := muOfS_lt_one hd
  have hμm : muOfS S ≤ m := by
    by_contra hcon
    push Not at hcon
    have hlt : l < muOfS S := lt_of_le_of_lt (le_max_left _ _) hcon
    have : R < rOfMu (muOfS S) := hl ⟨hlt, hμ1⟩
    linarith
  obtain ⟨hlam1, hlam2⟩ := lamTopOfDet_spec hd
  set lam := lamTopOfDet (mdet S) with hlam
  have hlam_sq : lam ^ 2 = 2 / 3 - muOfS S / 2 := by
    have : muOfS S = 4 / 3 - 2 * lam ^ 2 := rfl
    linarith
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam1
  have hxl : x ≤ lam := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have := cubic_mono hsx hxl
  linarith

/-- The compact set `{S ∈ S⁴ : d ≤ det S}`. -/
def Cset (d : ℝ) : Set M3 := {S | OnS4 S ∧ d ≤ mdet S}

theorem continuous_mtr : Continuous mtr := by
  unfold mtr
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)

theorem continuous_mmul_self : Continuous fun S : M3 => mmul S S := by
  unfold mmul
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous fun S : M3 => S i k := (continuous_apply k).comp (continuous_apply i)
  have h2 : Continuous fun S : M3 => S k j := (continuous_apply j).comp (continuous_apply k)
  exact h1.mul h2

theorem isClosed_Cset (d : ℝ) : IsClosed (Cset d) := by
  have : Cset d = (⋂ i, ⋂ j, {S : M3 | S i j = S j i}) ∩ {S | mtr S = 0} ∩
      {S | mtr (mmul S S) = 1} ∩ {S | d ≤ mdet S} := by
    ext S
    simp only [Cset, OnS4, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  refine ((IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) ((continuous_apply i).comp (continuous_apply j))
  · exact isClosed_eq continuous_mtr continuous_const
  · exact isClosed_eq (continuous_mtr.comp continuous_mmul_self) continuous_const
  · exact isClosed_le continuous_const mdet_contDiff.continuous

theorem isCompact_Cset (d : ℝ) : IsCompact (Cset d) := by
  refine (isCompact_closedBall (0 : M3) 1).of_isClosed_subset (isClosed_Cset d) ?_
  intro S hS
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hsum := mtr_mmul_self_eq_sum hS.1.1
  rw [hS.1.2.2] at hsum
  have h1 : S i j ^ 2 ≤ ∑ j', S i j' ^ 2 :=
    Finset.single_le_sum (f := fun j' => S i j' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', S i j' ^ 2 ≤ ∑ i', ∑ j', S i' j' ^ 2 :=
    Finset.single_le_sum (f := fun i' => ∑ j', S i' j' ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (S i j + 1), sq_nonneg (S i j - 1)]

/-- **F9, in terms of `E4`.** The sublevel set `{r ≤ R}` of the radial function lies in a compact subset of
`Yset`. -/
theorem sublevel_in_compact (R : ℝ) :
    ∃ K : Set E4, IsCompact K ∧ K ⊆ YsetCarrier ∧
      ∀ y ∈ YsetCarrier, rOfMu (muOfS (Sinv y)) ≤ R → y ∈ K := by
  obtain ⟨d, hd, hS⟩ := exists_det_bound R
  have hcont : ContinuousOn stereo (Cset d) := by
    intro S hS'
    have hne : mdet S ≠ -1 / (3 * Real.sqrt 6) := ne_of_gt (lt_of_lt_of_le hd hS'.2)
    exact (continuousAt_stereo (ne_of_lt (mtr_pole_lt_of_mdet_ne hS'.1 hne))).continuousWithinAt
  refine ⟨stereo '' Cset d, (isCompact_Cset d).image_of_continuousOn hcont, ?_, ?_⟩
  · rintro _ ⟨S, hS', rfl⟩
    have hne : mdet S ≠ -1 / (3 * Real.sqrt 6) := ne_of_gt (lt_of_lt_of_le hd hS'.2)
    show -1 / (3 * Real.sqrt 6) < mdet (Sinv (stereo S))
    rw [Sinv_stereo_of_mdet_ne hS'.1 hne]
    exact lt_of_lt_of_le hd hS'.2
  · intro y hy hr
    refine ⟨Sinv y, ⟨onS4_Sinv y, hS (Sinv y) (onS4_Sinv y) hy hr⟩, stereo_Sinv y⟩

end EinsteinSmallDiameter.AHBuild.FieldsF9Aux1
