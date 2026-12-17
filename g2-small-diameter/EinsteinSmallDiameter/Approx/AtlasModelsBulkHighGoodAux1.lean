import EinsteinSmallDiameter.Approx.AtlasModelsDefsModels

/-!
# `hiV_good`, auxiliary 1: `FlatGood` of the capped type (v) model `mdlV`

Generic in `(P, y, s)`: `FlatGood typeVGroupStd 16 Dm 0 (mdlV P y s hs)` as soon as `8 L_b/s ≤ Dm`.
Pieces: nearest `σ`-plane (`infDist ≤ 2L/s`), (A6) with the base translation `2γ`, `γᵢ = 2·round(yⁱ/2)` for the
reflected coordinates (`‖b‖ ≤ 8L_b/s`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace GoodAux

theorem coordL_eq (P : Params) (hP : P.L2 = P.L3) (i : Fin 7) : coordL P i = Scales.Lb P := by
  have : Scales.Lb P = P.L2 := by
    unfold Scales.Lb; rw [← hP, Real.sqrt_mul_self P.L2_pos.le]
  unfold coordL; split_ifs
  · exact this.symm
  · rw [← hP]; exact this.symm

theorem e_norm (i : Fin 7) : ‖E7.e i‖ = 1 := by
  have h : ‖E7.e i‖ ^ 2 = 1 := by
    rw [E7.norm_sq_eq]; simp [E7.coord_e, Finset.sum_ite_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h]; norm_num)

/-- Rounding to the nearest point of the lattice `2ℤ` (spacing `2c`, offset `o`). -/
theorem exists_round (x o c : ℝ) (hc : 0 < c) : ∃ m : ℤ, |x - (c * (2 * m) - o)| ≤ c := by
  refine ⟨round ((x + o) / (2 * c)), ?_⟩
  have h := abs_sub_round ((x + o) / (2 * c))
  have h2 : |x - (c * (2 * (round ((x + o) / (2 * c)) : ℤ)) - o)| =
      2 * c * |(x + o) / (2 * c) - round ((x + o) / (2 * c))| := by
    rw [← abs_of_pos (show 0 < 2 * c by positivity), ← abs_mul, abs_of_pos (show 0 < 2 * c by positivity)]
    congr 1; field_simp; ring
  rw [h2]
  nlinarith

/-- A vector moved by `u` in the coordinates `i ≠ j` of `ℝ⁷`: the point of the plane nearest in those coordinates. -/
theorem infDist_cyl_le (p : E7) (i j : Fin 7) (hij : i ≠ j) (a b : ℝ) :
    infDist p (cylPlane i j a b : Set E7) ≤ |E7.coord i p - a| + |E7.coord j p - b| := by
  set q : E7 := p + (a - E7.coord i p) • E7.e i + (b - E7.coord j p) • E7.e j with hq
  have hqm : q ∈ (cylPlane i j a b : Set E7) := by
    show E7.coord i q = a ∧ E7.coord j q = b
    simp only [hq, E7.coord_add, E7.coord_smul, E7.coord_e, if_true, hij, hij.symm, if_false]
    constructor <;> ring
  refine (infDist_le_dist_of_mem hqm).trans ?_
  rw [dist_eq_norm, hq]
  have : p - (p + (a - E7.coord i p) • E7.e i + (b - E7.coord j p) • E7.e j) =
      -((a - E7.coord i p) • E7.e i + (b - E7.coord j p) • E7.e j) := by abel
  rw [this, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, e_norm, e_norm, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, abs_sub_comm a,
    abs_sub_comm b]

theorem mdlV_infDist_le (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (p : E7) :
    infDist p (mdlV P y s hs).L ≤ 2 * (Scales.Lb P / s) := by
  have hP := hs.L23
  have hL : 0 < Scales.Lb P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos P.L2_pos P.L3_pos)
  have hc : 0 < Scales.Lb P / s := div_pos hL hs.pos
  obtain ⟨m, hm⟩ := exists_round (E7.coord 4 p) (Scales.Lb P * hY y 4 / s) (Scales.Lb P / s) hc
  obtain ⟨n, hn⟩ := exists_round (E7.coord 5 p) (Scales.Lb P * hY y 5 / s) (Scales.Lb P / s) hc
  have hpl : bplane P y s 0 m n = cylPlane 4 5 ((Scales.Lb P / s) * (2 * m) - Scales.Lb P * hY y 4 / s)
      ((Scales.Lb P / s) * (2 * n) - Scales.Lb P * hY y 5 / s) := by
    have h4 : coordL P 4 = Scales.Lb P := coordL_eq P hP 4
    have h5 : coordL P 5 = Scales.Lb P := coordL_eq P hP 5
    simp only [bplane, famIJ, famOff]
    simp
    rw [h4, h5]
    congr 1 <;> ring
  have hmem : bplane P y s 0 m n ∈ mdlLall P y s := ⟨(0, m, n), rfl⟩
  have hsub : ((bplane P y s 0 m n : AffineSubspace ℝ E7) : Set E7) ⊆ (mdlV P y s hs).L := by
    rw [mdlV_L]
    exact Set.subset_biUnion_of_mem (u := fun Q : AffineSubspace ℝ E7 => (Q : Set E7)) hmem
  have hne : ((bplane P y s 0 m n : AffineSubspace ℝ E7) : Set E7).Nonempty := by
    rw [hpl]
    refine ⟨E7.ofFun (fun j => if j = 4 then ((Scales.Lb P / s) * (2 * m) - Scales.Lb P * hY y 4 / s)
      else if j = 5 then ((Scales.Lb P / s) * (2 * n) - Scales.Lb P * hY y 5 / s) else 0), ?_, ?_⟩ <;> simp [cylPlane]
  refine (infDist_le_infDist_of_subset hsub hne).trans ?_
  rw [hpl]
  refine (infDist_cyl_le p 4 5 (by decide) _ _).trans ?_
  linarith

theorem sK_abs_le (k : Fin 8) (i : Fin 4) : |(sK k i : ℝ)| ≤ 2 := by
  fin_cases k <;> fin_cases i <;> simp [sK] <;> norm_num

theorem sgnR_abs (k : Fin 8) (i : Fin 7) : sgnR k i = 1 ∨ sgnR k i = -1 := by
  unfold sgnR; split_ifs <;> simp

theorem exists_sgnV (s0 : Fin 7 → Bool) (h : s0 ∈ signVecs) : ∃ k : Fin 8, sgnV k = s0 := by
  obtain ⟨n, hn, hn2⟩ := List.mem_iff_getElem.1 h
  have hlen : signVecs.length = 8 := by simp [signVecs]
  refine ⟨⟨n, by omega⟩, ?_⟩
  unfold sgnV
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hn2

/-- (A6) for `mdlV`: every `A ∈ signFg` is the linear part of an induced map with `‖b‖ ≤ 16 L_b/s`. -/
theorem mdlV_A6 (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (A : E7 ≃ₗᵢ[ℝ] E7) (hA : A ∈ signFg) :
    ∃ g ∈ inducedMaps P y s, g.A = A ∧ ‖g.b‖ ≤ 16 * (Scales.Lb P / s) := by
  have hP := hs.L23
  have hL : 0 < Scales.Lb P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos P.L2_pos P.L3_pos)
  have hc : 0 < Scales.Lb P / s := div_pos hL hs.pos
  obtain ⟨s0, hs0, rfl⟩ := GroupAux.mem_signFg hA
  obtain ⟨k, rfl⟩ := exists_sgnV s0 hs0
  set γ : Fin 4 → ℤ := fun i => if sgnV k (bIdx i) then 2 * round (hY y (bIdx i) / 2) else 0 with hγ
  set c : Fin 4 → ℝ := fun i => (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) -
      coordL P (bIdx i) * hY y (bIdx i) + coordL P (bIdx i) * (2 * γ i + sK k i)) / s with hcdef
  have hcb : ∀ i, |c i| ≤ 4 * (Scales.Lb P / s) := by
    intro i
    have hLc := coordL_eq P hP (bIdx i)
    have hsk := sK_abs_le k i
    have key : c i = (Scales.Lb P / s) * (sgnR k (bIdx i) * hY y (bIdx i) - hY y (bIdx i) + (2 * γ i + sK k i)) := by
      simp only [hcdef, hLc]; field_simp
    have hin : |sgnR k (bIdx i) * hY y (bIdx i) - hY y (bIdx i) + (2 * γ i + sK k i)| ≤ 4 := by
      by_cases hb : sgnV k (bIdx i) = true
      · have hr : sgnR k (bIdx i) = -1 := by unfold sgnR; simp [hb]
        have hg : γ i = 2 * round (hY y (bIdx i) / 2) := by simp [hγ, hb]
        have := abs_sub_round (hY y (bIdx i) / 2)
        rw [hr, hg]
        push_cast
        rw [abs_le] at this hsk ⊢
        constructor <;> nlinarith [this.1, this.2, hsk.1, hsk.2]
      · have hr : sgnR k (bIdx i) = 1 := by unfold sgnR; simp [hb]
        have hg : γ i = 0 := by simp [hγ, hb]
        rw [hr, hg]
        rw [abs_le] at hsk ⊢
        push_cast
        constructor <;> nlinarith [hsk.1, hsk.2]
    rw [key, abs_mul, abs_of_pos hc]
    calc Scales.Lb P / s * |sgnR k (bIdx i) * hY y (bIdx i) - hY y (bIdx i) + (2 * γ i + sK k i)|
        ≤ Scales.Lb P / s * 4 := mul_le_mul_of_nonneg_left hin hc.le
      _ = 4 * (Scales.Lb P / s) := by ring
  have hev : ∀ i, Even (γ i) := by
    intro i; simp only [hγ]; split_ifs
    · exact even_two_mul _
    · exact ⟨0, by simp⟩
  set b : E7 := ∑ i : Fin 4, c i • E7.e (bIdx i) with hb
  have hbc : ∀ j : Fin 4, E7.coord (bIdx j) b = c j := by
    intro j
    simp only [hb, map_sum, E7.coord_smul, E7.coord_e]
    fin_cases j <;> simp [bIdx, Fin.sum_univ_four]
  have hbn : ‖b‖ ≤ 16 * (Scales.Lb P / s) := by
    have h1 : ∀ i, ‖c i • E7.e (bIdx i)‖ ≤ 4 * (Scales.Lb P / s) := fun i => by
      rw [norm_smul, e_norm, mul_one, Real.norm_eq_abs]; exact hcb i
    calc ‖b‖ ≤ ∑ i : Fin 4, ‖c i • E7.e (bIdx i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, 4 * (Scales.Lb P / s) := Finset.sum_le_sum (fun i _ => h1 i)
      _ = 16 * (Scales.Lb P / s) := by simp; ring
  refine ⟨⟨signIso (sgnV k), b, signFg_fix_phi _ hA⟩, ⟨k, γ, ?_, ?_, rfl, ?_⟩, rfl, hbn⟩
  · exact (hev 0).sub (hev 2)
  · exact (hev 1).sub (hev 3)
  · intro i; exact hbc i

theorem hiW_ge (t : ℝ) (ht : 0 < t) : 4 ≤ hiW t := by
  unfold hiW modelS
  have : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ht.le _
  linarith

theorem mdlV_flatGood_of (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (Dm : ℝ)
    (hD : 16 * (Scales.Lb P / s) ≤ Dm) : FlatGood typeVGroupStd 16 Dm 0 (mdlV P y s hs) := by
  have hL : 0 < Scales.Lb P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos P.L2_pos P.L3_pos)
  have hc1 : 1 ≤ Scales.Lb P / s := by
    rw [le_div_iff₀ hs.pos]; linarith [hs.le]
  have hcpos : 0 ≤ Scales.Lb P / s := by linarith
  refine ⟨le_refl _, ?_, ?_⟩
  · intro d hd
    have hd' : d = max 1 (Scales.Lb P / s) := by
      simpa [mdlV] using hd.symm
    refine ⟨?_, fun p => ?_, fun A hA => ?_⟩
    · rw [hd', max_eq_right hc1]; linarith
    · exact (mdlV_infDist_le P y s hs p).trans (by linarith)
    · obtain ⟨g, hg, hgA, hgb⟩ := mdlV_A6 P y s hs A hA
      exact ⟨g, hg, hgA, hgb.trans hD⟩
  · intro h
    exact absurd h (by simp [mdlV])

theorem mdlV_good (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (t : ℝ) (ht : 0 < t)
    (hc : hiC1 t ≤ s / Scales.Lb P) : FlatGood typeVGroupStd 16 (hiDc t) 0 (mdlV P y s hs) := by
  have hW := hiW_ge t ht
  have hL : 0 < Scales.Lb P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos P.L2_pos P.L3_pos)
  refine mdlV_flatGood_of P y s hs _ ?_
  have h1 : Scales.Lb P / s ≤ 4 * hiW t + 1 := by
    have hpos : 0 < hiC1 t := by unfold hiC1; positivity
    have : Scales.Lb P / s = 1 / (s / Scales.Lb P) := by field_simp
    rw [this]
    have h2 : 1 / (s / Scales.Lb P) ≤ 1 / hiC1 t := one_div_le_one_div_of_le hpos hc
    have h3 : 1 / hiC1 t = 4 * hiW t + 1 := by unfold hiC1; field_simp
    linarith
  unfold hiDc
  linarith

end GoodAux

end Approx
end EinsteinSmallDiameter
