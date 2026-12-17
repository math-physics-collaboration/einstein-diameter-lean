import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighGoodAux1

/-!
# `hiIV_good`, auxiliary 2: (A7) for the coarse cluster model `mdlIV`

Plan: in the regime `L_b/s > 2W` two planes of the cluster (planes meeting `closedBall 0 W`) that share a normal coordinate
have the same integer offset there; the offset parities of the four families make the cluster at most two planes.
Along the ray `l·(e₂+e₃+e₄+e₅)/2`, a plane with normal coordinates `i, j` and offsets `a, b` has
`dist² ≥ (l/2 − a)² + (l/2 − b)² ≥ (l − (a+b))²/2`, so each plane excludes at most one of the three points `l ∈ {0, 3T, 6T}`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace GoodAux

/-- The integer offsets of the base plane family `f` (the integers behind `famOff`). -/
def offZ (f : Fin 4) (m n : ℤ) : ℤ × ℤ :=
  (![fun m n : ℤ => ((2 * m : ℤ), (2 * n : ℤ)), fun m n : ℤ => ((2 * m + 1 : ℤ), (2 * n + 1 : ℤ)),
    fun m n : ℤ => ((2 * m : ℤ), (2 * n + 1 : ℤ)), fun m n : ℤ => ((2 * m : ℤ), (2 * n + 1 : ℤ))] :
      Fin 4 → ℤ → ℤ → ℤ × ℤ) f m n

theorem famOff_eq (f : Fin 4) (m n : ℤ) :
    famOff f m n = (((offZ f m n).1 : ℝ), ((offZ f m n).2 : ℝ)) := by
  fin_cases f <;> simp [famOff, offZ]

/-- The integer offset of the plane `(f, m, n)` in the coordinate `j` (if `j` is one of its normal coordinates). -/
def ofs (f : Fin 4) (m n : ℤ) (j : Fin 7) : Option ℤ :=
  if j = (famIJ f).1 then some (offZ f m n).1 else if j = (famIJ f).2 then some (offZ f m n).2 else none

/-- The partner family (the one with no shared normal coordinate). -/
def pt : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem pt_ne (f : Fin 4) : pt f ≠ f := by fin_cases f <;> decide
theorem pt_pt (f : Fin 4) : pt (pt f) = f := by fin_cases f <;> decide

theorem comb (f f' : Fin 4) (m n m' n' : ℤ)
    (h : ∀ j : Fin 7, ∀ o o' : ℤ, ofs f m n j = some o → ofs f' m' n' j = some o' → o = o') :
    (f = f' ∧ m = m' ∧ n = n') ∨ f' = pt f := by
  have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  fin_cases f <;> fin_cases f' <;> simp [ofs, famIJ, offZ, pt] at h2 h3 h4 h5 ⊢ <;> omega

theorem pigeon {X : Type*} (S : Set X) (m : X → ℝ) (T : ℝ) (hT : 0 < T)
    (h3 : ∀ Q0 ∈ S, ∀ Q1 ∈ S, ∀ Q2 ∈ S, Q0 = Q1 ∨ Q0 = Q2 ∨ Q1 = Q2) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 6 * T ∧ ∀ Q ∈ S, 2 * T ^ 2 ≤ (l - m Q) ^ 2 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨Q0, h0, c0⟩ := hcon 0 le_rfl (by linarith)
  obtain ⟨Q1, h1, c1⟩ := hcon (3 * T) (by linarith) (by linarith)
  obtain ⟨Q2, h2, c2⟩ := hcon (6 * T) (by linarith) le_rfl
  rcases h3 Q0 h0 Q1 h1 Q2 h2 with h | h | h
  · subst h; nlinarith [sq_nonneg (m Q0 - 3 * T / 2)]
  · subst h; nlinarith [sq_nonneg (m Q0 - 3 * T)]
  · subst h; nlinarith [sq_nonneg (m Q1 - 9 * T / 2)]

/-- A triple `(f, m, n)` is in the cluster when its plane meets `closedBall 0 W`. -/
def inCl (P : Params) (y : H) (s W : ℝ) (τ : Fin 4 × ℤ × ℤ) : Prop :=
  ((bplane P y s τ.1 τ.2.1 τ.2.2 : AffineSubspace ℝ E7) ∩ closedBall (0 : E7) W : Set E7).Nonempty

theorem abs_coord_le (i : Fin 7) (x : E7) : |E7.coord i x| ≤ ‖x‖ := by
  have h : E7.coord i x * E7.coord i x ≤ ‖x‖ ^ 2 := by
    rw [E7.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k => E7.coord k x * E7.coord k x) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by nlinarith) (norm_nonneg _)

theorem coord_sq_add_le (i j : Fin 7) (hij : i ≠ j) (x : E7) :
    E7.coord i x ^ 2 + E7.coord j x ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [E7.norm_sq_eq]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => E7.coord k x * E7.coord k x)
    (Finset.subset_univ {i, j}) (fun k _ _ => mul_self_nonneg _)
  rw [Finset.sum_pair hij] at this
  nlinarith

theorem famIJ_prop (f : Fin 4) : (famIJ f).1 ≠ (famIJ f).2 ∧ 2 ≤ ((famIJ f).1 : ℕ) ∧ ((famIJ f).1 : ℕ) ≤ 5 ∧
    2 ≤ ((famIJ f).2 : ℕ) ∧ ((famIJ f).2 : ℕ) ≤ 5 := by
  fin_cases f <;> simp [famIJ] <;> decide

theorem inCl_bound (P : Params) (hP : P.L2 = P.L3) (y : H) (s W : ℝ) (hs : 0 < s) (τ : Fin 4 × ℤ × ℤ)
    (hτ : inCl P y s W τ) (j : Fin 7) (o : ℤ) (ho : ofs τ.1 τ.2.1 τ.2.2 j = some o) :
    |(Scales.Lb P * (o : ℝ) - Scales.Lb P * hY y j) / s| ≤ W := by
  obtain ⟨x, hxQ, hxB⟩ := hτ
  have hxn : ‖x‖ ≤ W := by simpa [mem_closedBall, dist_zero_right] using hxB
  obtain ⟨f, m, n⟩ := τ
  simp only [bplane] at hxQ
  have hxQ' : E7.coord (famIJ f).1 x = ((coordL P (famIJ f).1 * (famOff f m n).1 - coordL P (famIJ f).1 * hY y (famIJ f).1) / s) ∧
      E7.coord (famIJ f).2 x = ((coordL P (famIJ f).2 * (famOff f m n).2 - coordL P (famIJ f).2 * hY y (famIJ f).2) / s) := hxQ
  rw [famOff_eq] at hxQ'
  simp only [ofs] at ho
  split_ifs at ho with h1 h2
  · have ho' : (offZ f m n).1 = o := Option.some.inj ho
    rw [← ho', ← coordL_eq P hP j, h1]
    rw [← hxQ'.1]
    exact (abs_coord_le _ x).trans hxn
  · have ho' : (offZ f m n).2 = o := Option.some.inj ho
    rw [← ho', ← coordL_eq P hP j, h2]
    rw [← hxQ'.2]
    exact (abs_coord_le _ x).trans hxn

theorem inCl_share (P : Params) (hP : P.L2 = P.L3) (y : H) (s W : ℝ) (hs : 0 < s)
    (hc : 2 * W < Scales.Lb P / s) (τ τ' : Fin 4 × ℤ × ℤ) (h : inCl P y s W τ) (h' : inCl P y s W τ')
    (j : Fin 7) (o o' : ℤ) (ho : ofs τ.1 τ.2.1 τ.2.2 j = some o) (ho' : ofs τ'.1 τ'.2.1 τ'.2.2 j = some o') :
    o = o' := by
  have h1 := inCl_bound P hP y s W hs τ h j o ho
  have h2 := inCl_bound P hP y s W hs τ' h' j o' ho'
  by_contra hne
  have hL : 0 < Scales.Lb P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos P.L2_pos P.L3_pos)
  have hdiff : (Scales.Lb P * (o : ℝ) - Scales.Lb P * hY y j) / s - (Scales.Lb P * (o' : ℝ) - Scales.Lb P * hY y j) / s =
      (Scales.Lb P / s) * ((o : ℝ) - o') := by field_simp; ring
  have h3 : |(Scales.Lb P / s) * ((o : ℝ) - o')| ≤ 2 * W := by
    rw [← hdiff]
    calc _ ≤ |(Scales.Lb P * (o : ℝ) - Scales.Lb P * hY y j) / s| + |(Scales.Lb P * (o' : ℝ) - Scales.Lb P * hY y j) / s| :=
          abs_sub _ _
      _ ≤ W + W := add_le_add h1 h2
      _ = 2 * W := by ring
  have h4 : (1 : ℝ) ≤ |((o : ℝ) - o')| := by
    have : (1 : ℤ) ≤ |o - o'| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast this
  rw [abs_mul, abs_of_pos (div_pos hL hs)] at h3
  nlinarith [div_pos hL hs]

theorem cluster_three (P : Params) (hP : P.L2 = P.L3) (y : H) (s W : ℝ) (hs : 0 < s)
    (hc : 2 * W < Scales.Lb P / s) :
    ∀ τ0 ∈ {τ | inCl P y s W τ}, ∀ τ1 ∈ {τ | inCl P y s W τ}, ∀ τ2 ∈ {τ | inCl P y s W τ},
      τ0 = τ1 ∨ τ0 = τ2 ∨ τ1 = τ2 := by
  intro τ0 h0 τ1 h1 τ2 h2
  have pair : ∀ a ∈ {τ | inCl P y s W τ}, ∀ b ∈ {τ | inCl P y s W τ}, a = b ∨ b.1 = pt a.1 := by
    intro a ha b hb
    have := comb a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2 (fun j o o' h h' => inCl_share P hP y s W hs hc a b ha hb j o o' h h')
    rcases this with ⟨h1, h2, h3⟩ | h
    · left; exact Prod.ext h1 (Prod.ext h2 h3)
    · right; exact h
  by_cases e01 : τ0 = τ1
  · exact Or.inl e01
  by_cases e02 : τ0 = τ2
  · exact Or.inr (Or.inl e02)
  by_cases e12 : τ1 = τ2
  · exact Or.inr (Or.inr e12)
  exfalso
  have p1 := (pair τ0 h0 τ1 h1).resolve_left e01
  have p2 := (pair τ0 h0 τ2 h2).resolve_left e02
  have p3 := (pair τ1 h1 τ2 h2).resolve_left e12
  rw [p1, p2] at p3
  exact pt_ne τ0.1 (by simpa [pt_pt] using p3)

theorem mdlIV_A7 (P : Params) (y : H) (s W : ℝ) (hs : MdlScale P s) (hne : (mdlLcl P y s W).Nonempty)
    (hc : 2 * W < Scales.Lb P / s) (T : ℝ) (hT : 0 ≤ T) :
    ∃ p : E7, ‖p‖ ≤ 6 * (T + 1) ∧ T ≤ infDist p (mdlIV P y s W hs hne).L := by
  have hP := hs.L23
  rcases hT.eq_or_lt with h0 | hT'
  · subst h0
    exact ⟨0, by simp, infDist_nonneg⟩
  have hLne : (mdlIV P y s W hs hne).L.Nonempty := by
    have hne' := hne
    obtain ⟨Q, hQ⟩ := hne'
    obtain ⟨x, hx1, hx2⟩ := hQ.2
    show (⋃ Q ∈ mdlLcl P y s W, (Q : Set E7)).Nonempty
    exact ⟨x, Set.mem_biUnion hQ hx1⟩
  let A : Fin 4 × ℤ × ℤ → ℝ := fun τ => (coordL P (famIJ τ.1).1 * (famOff τ.1 τ.2.1 τ.2.2).1 -
    coordL P (famIJ τ.1).1 * hY y (famIJ τ.1).1) / s
  let B : Fin 4 × ℤ × ℤ → ℝ := fun τ => (coordL P (famIJ τ.1).2 * (famOff τ.1 τ.2.1 τ.2.2).2 -
    coordL P (famIJ τ.1).2 * hY y (famIJ τ.1).2) / s
  obtain ⟨l, hl0, hl6, hl⟩ := pigeon {τ | inCl P y s W τ} (fun τ => A τ + B τ) T hT'
    (cluster_three P hP y s W hs.pos hc)
  let p : E7 := E7.ofFun (fun j => if (2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 5) then l / 2 else 0)
  have hpc : ∀ j : Fin 7, 2 ≤ (j : ℕ) → (j : ℕ) ≤ 5 → E7.coord j p = l / 2 := by
    intro j h1 h2; simp [p, E7.coord_ofFun, h1, h2]
  have hpn : ‖p‖ = l := by
    have : ‖p‖ ^ 2 = l ^ 2 := by
      rw [E7.norm_sq_eq]
      simp [p, E7.coord_ofFun, Fin.sum_univ_succ]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hl0).1 this
  refine ⟨p, by rw [hpn]; linarith, ?_⟩
  rw [Metric.le_infDist hLne]
  intro q hq
  rw [mdlIV_L] at hq
  simp only [Set.mem_iUnion] at hq
  obtain ⟨Q, hQ, hqQ⟩ := hq
  obtain ⟨⟨⟨f, m, n⟩, rfl⟩, hmeet⟩ := hQ
  have hτ : inCl P y s W (f, m, n) := hmeet
  have hlτ := hl (f, m, n) hτ
  obtain ⟨hij, hi1, hi2, hj1, hj2⟩ := famIJ_prop f
  have hq' : E7.coord (famIJ f).1 q = A (f, m, n) ∧ E7.coord (famIJ f).2 q = B (f, m, n) := hqQ
  have hs1 := coord_sq_add_le (famIJ f).1 (famIJ f).2 hij (p - q)
  simp only [map_sub] at hs1
  rw [hpc _ hi1 hi2, hpc _ hj1 hj2, hq'.1, hq'.2] at hs1
  have hfin : T ^ 2 ≤ ‖p - q‖ ^ 2 := by
    nlinarith [sq_nonneg (A (f, m, n) - B (f, m, n))]
  rw [dist_eq_norm]
  exact (le_abs_self T).trans (abs_le_of_sq_le_sq hfin (norm_nonneg _))

end GoodAux

end Approx
end EinsteinSmallDiameter
