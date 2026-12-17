import EinsteinSmallDiameter.Approx.AtlasEndCoverAux1

/-!
# Core end pieces: the finite cover, part 2: valid pieces and the value at `v = 0`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

/-- The compact set of `x`-centres of the section `b`. -/
def aecK (I : ConstructionInput) (b : Bool) : Set E3 :=
  {x | 3 * I.P.R / 2 ≤ I.P.gs * ‖x‖ ∧ I.P.gs * ‖x‖ ≤ 3 * Scales.rc I.P / 2 ∧
    0 ≤ (if b then (1 : ℝ) else -1) * x 2}

/-- The (constant) radius of the `x`-boxes. -/
noncomputable def aecδ (I : ConstructionInput) : ℝ := 3 * I.P.R / (2 * I.P.gs) / 64

theorem aecδ_pos (I : ConstructionInput) : 0 < aecδ I := by
  have := I.P.gs_pos; have := I.P.R_pos
  unfold aecδ; positivity

theorem aecδ_mul (I : ConstructionInput) : I.P.gs * aecδ I = 3 * I.P.R / 128 := by
  have := I.P.gs_pos
  unfold aecδ; field_simp; ring

theorem aecK_compact (I : ConstructionInput) (b : Bool) : IsCompact (aecK I b) := by
  have hgs := I.P.gs_pos
  have c1 : Continuous fun x : E3 => I.P.gs * ‖x‖ := continuous_const.mul continuous_norm
  have c2 : Continuous fun x : E3 => (if b then (1 : ℝ) else -1) * x 2 :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
      (isClosed_le continuous_const c2))
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 3 * Scales.rc I.P / 2 / I.P.gs)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, le_div_iff₀ hgs]
    have := hx.2.1
    linarith

/-- The piece of the cover at the centres `(nc, xc)`, section `b`, family `F`. -/
noncomputable def aecPiece (I : ConstructionInput) (F : Fam) (b : Bool) (nc xc : E3) (d : CoreCover I.P I.AH) :
    CoreEndPiece I :=
  ⟨F, b, nc, xc, 1, aecδ I, I.P.gs * (‖xc‖ - aecδ I), I.P.gs * (‖xc‖ + aecδ I), d⟩

theorem aec_ok (I : ConstructionInput) (hr1 : I.P.r1 = I.P.LT / 4) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ 1 / 32)
    (b : Bool) (nc xc : E3) (F : Fam) (d : CoreCover I.P I.AH) (hxc : xc ∈ aecK I b) :
    CoreEndPieceOK I c₀ (aecPiece I F b nc xc d) := by
  have hgs := I.P.gs_pos
  have hRpos := I.P.R_pos
  have hhR := I.hR
  have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
  obtain ⟨hν1, hν2, hσ⟩ := hxc
  set ν := ‖xc‖ with hν
  have hδ := aecδ_mul I
  have hδpos := aecδ_pos I
  set δ := aecδ I with hδdef
  have hνδ : 64 * δ ≤ ν := by
    refine le_of_mul_le_mul_left ?_ hgs
    nlinarith
  have hν0 : 0 < ν := by linarith
  have hrad : 2 * δ + c₀ * (I.P.gs * (ν + δ)) / I.P.gs ≤ ν / 8 := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hgs.ne']
    nlinarith
  have key : ∀ x ∈ (aecPiece I F b nc xc d).xBall c₀, ‖x - xc‖ ≤ ν / 8 := by
    intro x hx
    rw [CoreEndPiece.xBall, mem_closedBall, dist_eq_norm] at hx
    exact hx.trans hrad
  have hx3 : ∀ x : E3, ‖x - xc‖ ≤ ν / 8 → 7 / 8 * ν ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 8 * ν ∧
      -(ν / 8) ≤ (if b then (1 : ℝ) else -1) * x 2 := by
    intro x hx
    have h1 := norm_sub_norm_le x xc
    have h2 := norm_sub_norm_le xc x
    rw [norm_sub_rev] at h2
    have h3 : ‖(x - xc) 2‖ ≤ ‖x - xc‖ := PiLp.norm_apply_le (x - xc) 2
    rw [Real.norm_eq_abs, abs_le, PiLp.sub_apply] at h3
    refine ⟨by linarith, by linarith, ?_⟩
    cases b <;> simp at hσ ⊢ <;> linarith [h3.1, h3.2]
  unfold CoreEndPieceOK aecPiece
  simp only []
  refine ⟨hc₀, one_pos, hδpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [hr1, hrc]; linarith
  · intro x hx
    obtain ⟨a1, a2, a3⟩ := hx3 x (key x hx)
    have hgx : I.P.gs * (7 / 8 * ν) ≤ I.P.gs * ‖x‖ := mul_le_mul_of_nonneg_left a1 hgs.le
    refine ⟨?_, by nlinarith, ?_⟩
    · refine lt_of_mul_lt_mul_left ?_ hgs.le
      nlinarith
    · cases b <;> simp at a3 ⊢ <;> linarith
  · by_cases hcase : I.P.gs * ν ≤ 4 * Scales.rc I.P / 5
    · left
      intro x hx
      obtain ⟨a1, a2, a3⟩ := hx3 x (key x hx)
      have hgx : I.P.gs * ‖x‖ ≤ I.P.gs * (9 / 8 * ν) := mul_le_mul_of_nonneg_left a2 hgs.le
      have : 0 < Scales.rc I.P := by rw [hrc]; linarith [I.P.LT_pos]
      nlinarith
    · right
      intro x hx
      obtain ⟨a1, a2, a3⟩ := hx3 x (key x hx)
      have hgx : I.P.gs * ‖x‖ ≤ I.P.gs * (9 / 8 * ν) := mul_le_mul_of_nonneg_left a2 hgs.le
      have hgx' : I.P.gs * (7 / 8 * ν) ≤ I.P.gs * ‖x‖ := mul_le_mul_of_nonneg_left a1 hgs.le
      have : 0 < Scales.rc I.P := by rw [hrc]; linarith [I.P.LT_pos]
      constructor <;> nlinarith

/-- The `E8`-point with coordinates `a` (`0..2`), `u` (`3..5`), `ψ` (`6`), `s` (`7`). -/
noncomputable def aecMk (a u : E3) (ψ s : ℝ) : E8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if h : i.1 < 3 then a.ofLp ⟨i.1, h⟩ else if h2 : i.1 < 6 then u.ofLp ⟨i.1 - 3, by omega⟩
    else if i.1 = 6 then ψ else s)

theorem aecMk_q03 (a u : E3) (ψ s : ℝ) : q03 (aecMk a u ψ s) = a := by
  ext i; fin_cases i <;> simp [q03, aecMk]

theorem aecMk_q36 (a u : E3) (ψ s : ℝ) : q36 (aecMk a u ψ s) = u := by
  ext i; fin_cases i <;> simp [q36, aecMk]

theorem aecMk_6 (a u : E3) (ψ s : ℝ) : aecMk a u ψ s 6 = ψ := by
  simp [aecMk]

theorem aecMk_7 (a u : E3) (ψ s : ℝ) : aecMk a u ψ s 7 = s := by
  simp [aecMk]

/-- Value of the family at `v = 0` on the parameters of the piece (inside the boxes). -/
theorem aec_psi_zero (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (hδn : 0 < B.δn) (hδx : 0 < B.δx)
    (q : E8) (h1 : ‖q03 q‖ ≤ B.δn) (h2 : ‖q36 q‖ ≤ B.δx) (h3 : q 6 ∈ Set.Icc 0 (2 * Real.pi)) :
    coreEndPsi I c₀ B q 0 = coreMap I B.F (toCoreCover I B.d
      (B.nc + q03 q, I.AH.endMap (ghZ B.north (B.xc + q36 q) (q 6)))) := by
  have hN : aendN I c₀ B (q, 0) = B.nc + q03 q := by
    unfold aendN
    simp [acpt_sqBall_zero, acpt_sqBall_eq hδn h1]
  have hX : aendX I c₀ B (q, 0) = B.xc + q36 q := by
    unfold aendX
    simp [acpt_sqBall_zero, acpt_sqBall_eq hδx h2]
  have hΨ : aendΨ I c₀ B (q, 0) = q 6 := by
    unfold aendΨ
    simp [acpt_sqBall_zero, acpt_sqIcc_eq (by positivity : (0 : ℝ) < 2 * Real.pi) h3]; exact Or.inr rfl
  have e : coreEndPsi I c₀ B q 0 = coreMap I B.F (aendF I c₀ B (q, 0)) := aend_psi_eq I c₀ B (q, 0)
  rw [e]
  unfold aendF aendP
  rw [hN, hX, hΨ]

end Approx
end EinsteinSmallDiameter
