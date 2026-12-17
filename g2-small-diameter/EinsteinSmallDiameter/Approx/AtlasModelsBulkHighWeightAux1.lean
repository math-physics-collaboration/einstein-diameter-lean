import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx

/-!
# Helpers for `AtlasModelsBulkHighWeight.lean`, part 1: base geometry

Distance of a point `p` of the model space to the base planes `cylPlane` and the comparison with the transverse radii
`rPlane` (`Construction.Xpl_fst/snd/thd`): for a point `y'` of `H` whose base coordinates are `Lᵢ y'ⁱ = Lᵢ yⁱ + s pⁱ`,
`s · dist(p, L) ≤ rmin y' ≤ s · dist(p, L) + L_T` (`L` the union of the rescaled base planes at `y`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem whx_norm_sq_ge (w : E7) {i j : Fin 7} (hij : i ≠ j) :
    E7.coord i w * E7.coord i w + E7.coord j w * E7.coord j w ≤ ‖w‖ ^ 2 := by
  rw [E7.norm_sq_eq, ← Finset.sum_pair hij (f := fun k => E7.coord k w * E7.coord k w)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => mul_self_nonneg _)

theorem whx_cyl_dist_ge (p z : E7) {i j : Fin 7} (hij : i ≠ j) {a b : ℝ} (hz : z ∈ (cylPlane i j a b : Set E7)) :
    (E7.coord i p - a) ^ 2 + (E7.coord j p - b) ^ 2 ≤ ‖p - z‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := hz
  have := whx_norm_sq_ge (p - z) hij
  simp only [map_sub, h1, h2] at this
  nlinarith

theorem whx_cyl_dist_le (p : E7) {i j : Fin 7} (hij : i ≠ j) (a b : ℝ) :
    ∃ z ∈ (cylPlane i j a b : Set E7), ‖p - z‖ ^ 2 = (E7.coord i p - a) ^ 2 + (E7.coord j p - b) ^ 2 := by
  refine ⟨E7.ofFun (fun k => if k = i then a else if k = j then b else E7.coord k p), ⟨?_, ?_⟩, ?_⟩
  · simp
  · simp [hij.symm]
  · rw [E7.norm_sq_eq, Finset.sum_eq_add i j hij]
    · simp [hij.symm]; ring
    · intro c _ hc
      simp [hc.1, hc.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h


/-! ### The plane array in the model coordinates -/

theorem whx_bplane0 (P : Params) (y : H) (s : ℝ) (m n : ℤ) :
    bplane P y s 0 m n = cylPlane 4 5 ((P.L2 * (2 * m) - P.L2 * y.y4) / s) ((P.L3 * (2 * n) - P.L3 * y.y5) / s) := by
  simp [bplane, famIJ, famOff, coordL, hY]

theorem whx_bplane1 (P : Params) (y : H) (s : ℝ) (m n : ℤ) :
    bplane P y s 1 m n = cylPlane 2 3 ((P.L2 * (2 * m + 1) - P.L2 * y.y2) / s) ((P.L3 * (2 * n + 1) - P.L3 * y.y3) / s) := by
  simp [bplane, famIJ, famOff, coordL, hY]

theorem whx_bplane2 (P : Params) (y : H) (s : ℝ) (m n : ℤ) :
    bplane P y s 2 m n = cylPlane 2 5 ((P.L2 * (2 * m) - P.L2 * y.y2) / s) ((P.L3 * (2 * n + 1) - P.L3 * y.y5) / s) := by
  simp [bplane, famIJ, famOff, coordL, hY]

theorem whx_bplane3 (P : Params) (y : H) (s : ℝ) (m n : ℤ) :
    bplane P y s 3 m n = cylPlane 3 4 ((P.L3 * (2 * m) - P.L3 * y.y3) / s) ((P.L2 * (2 * n + 1) - P.L2 * y.y4) / s) := by
  simp [bplane, famIJ, famOff, coordL, hY]


/-! ### Transverse coordinates of the four families -/

theorem whx_inv45 (F : Fam) (y : H) :
    (F = Fam.F0 → ((Phi F)⁻¹ y).y4 = y.y4 ∧ ((Phi F)⁻¹ y).y5 = y.y5) ∧
    (F = Fam.F3 → ((Phi F)⁻¹ y).y4 = y.y2 - 1 ∧ ((Phi F)⁻¹ y).y5 = y.y3 - 1) ∧
    (F = Fam.F1 → ((Phi F)⁻¹ y).y4 = y.y2 ∧ ((Phi F)⁻¹ y).y5 = 1 - y.y5) ∧
    (F = Fam.F2 → ((Phi F)⁻¹ y).y4 = y.y4 - 1 ∧ ((Phi F)⁻¹ y).y5 = y.y3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [Phi]
  · rintro rfl
    have : (Phi Fam.F3)⁻¹ y = Phi3inv y := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi3_inv y).symm
    rw [this]; simp [Phi3inv]
  · rintro rfl
    have : (Phi Fam.F1)⁻¹ y = Phi1inv y := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi1_inv y).symm
    rw [this]; simp [Phi1inv]
  · rintro rfl
    have : (Phi Fam.F2)⁻¹ y = Phi2inv y := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi2_inv y).symm
    rw [this]; simp [Phi2inv]

/-- Base coordinates `y'ⁱ = yⁱ + s pⁱ / Lᵢ`, `i = 2..5`. -/
def WhBase (P : Params) (y0 y' : H) (s : ℝ) (p : E7) : Prop :=
  y'.y2 = y0.y2 + s * E7.coord 2 p / P.L2 ∧ y'.y3 = y0.y3 + s * E7.coord 3 p / P.L3 ∧
    y'.y4 = y0.y4 + s * E7.coord 4 p / P.L2 ∧ y'.y5 = y0.y5 + s * E7.coord 5 p / P.L3

theorem whx_exists_c (w : ℝ) : ∃ c : ℤ, c % 2 = 0 ∧ |w - c| ≤ 1 := by
  refine ⟨2 * ⌊(w + 1) / 2⌋, by omega, ?_⟩
  have h1 := Int.floor_le ((w + 1) / 2)
  have h2 := Int.lt_floor_add_one ((w + 1) / 2)
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem whx_pl_c (F : Fam) (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) (L2 L3 LT : ℝ) (hLT : 0 ≤ LT) (y : H) :
    ∃ pl : PlaneIdx, pl.F = F ∧ pl.a = a ∧ pl.b = b ∧ |(Xpl L2 L3 LT pl y).2.2| ≤ LT := by
  set z := (Phi F)⁻¹ y with hz
  obtain ⟨c, hc, hcw⟩ := whx_exists_c (z.y6 - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a))
  refine ⟨⟨F, a, b, c, ⟨ha, hb, hc⟩⟩, rfl, rfl, rfl, ?_⟩
  rw [Xpl_thd]
  show |LT * (z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a))| ≤ LT
  rw [abs_mul, abs_of_nonneg hLT]
  have : z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a) = z.y6 - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a) - c := by ring
  rw [this]
  nlinarith [abs_nonneg (z.y6 - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a) - c)]

theorem whx_sqrt_le (X1 X2 X3 D LT : ℝ) (hD : 0 ≤ D) (hLT : 0 ≤ LT) (h12 : X1 ^ 2 + X2 ^ 2 ≤ D ^ 2)
    (h3 : |X3| ≤ LT) : Real.sqrt (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) ≤ D + LT := by
  rw [Real.sqrt_le_left (by positivity)]
  have : X3 ^ 2 ≤ LT ^ 2 := by
    have := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
    simpa using this
  nlinarith

theorem whx_sqrt_ge (X1 X2 X3 D : ℝ) (_hD : 0 ≤ D) (h12 : D ^ 2 ≤ X1 ^ 2 + X2 ^ 2) :
    D ≤ Real.sqrt (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg X3])


theorem whx_X12 (P : Params) (y0 y' : H) (s : ℝ) (hs : 0 < s) (p : E7) (hb : WhBase P y0 y' s p)
    (f : Fin 4) (m n : ℤ) (pl : PlaneIdx)
    (hpl : (f = 0 ∧ pl.F = Fam.F0 ∧ pl.a = 2 * m ∧ pl.b = 2 * n) ∨ (f = 1 ∧ pl.F = Fam.F3 ∧ pl.a = 2 * m ∧ pl.b = 2 * n) ∨
      (f = 2 ∧ pl.F = Fam.F1 ∧ pl.a = 2 * m ∧ pl.b = -(2 * n)) ∨ (f = 3 ∧ pl.F = Fam.F2 ∧ pl.a = 2 * n ∧ pl.b = 2 * m)) :
    ∃ α β : ℝ, bplane P y0 s f m n = cylPlane (famIJ f).1 (famIJ f).2 α β ∧
      (Xpl P.L2 P.L3 P.LT pl y').1 ^ 2 + (Xpl P.L2 P.L3 P.LT pl y').2.1 ^ 2 =
        s ^ 2 * ((E7.coord (famIJ f).1 p - α) ^ 2 + (E7.coord (famIJ f).2 p - β) ^ 2) := by
  have hs0 : s ≠ 0 := hs.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  obtain ⟨hb2, hb3, hb4, hb5⟩ := hb
  obtain ⟨i0, i3, i1, i2⟩ := whx_inv45 pl.F y'
  rcases hpl with ⟨rfl, hF, ha, hb'⟩ | ⟨rfl, hF, ha, hb'⟩ | ⟨rfl, hF, ha, hb'⟩ | ⟨rfl, hF, ha, hb'⟩
  · obtain ⟨e4, e5⟩ := i0 hF
    refine ⟨_, _, whx_bplane0 P y0 s m n, ?_⟩
    rw [Xpl_fst, Xpl_snd, e4, e5, ha, hb', hb4, hb5]
    simp only [famIJ]
    norm_num
    push_cast
    field_simp
    ring
  · obtain ⟨e4, e5⟩ := i3 hF
    refine ⟨_, _, whx_bplane1 P y0 s m n, ?_⟩
    rw [Xpl_fst, Xpl_snd, e4, e5, ha, hb', hb2, hb3]
    simp only [famIJ]
    norm_num
    push_cast
    field_simp
    ring
  · obtain ⟨e4, e5⟩ := i1 hF
    refine ⟨_, _, whx_bplane2 P y0 s m n, ?_⟩
    rw [Xpl_fst, Xpl_snd, e4, e5, ha, hb', hb2, hb5]
    simp only [famIJ]
    norm_num
    push_cast
    field_simp
    ring
  · obtain ⟨e4, e5⟩ := i2 hF
    refine ⟨_, _, whx_bplane3 P y0 s m n, ?_⟩
    rw [Xpl_fst, Xpl_snd, e4, e5, ha, hb', hb3, hb4]
    simp only [famIJ]
    norm_num
    push_cast
    field_simp
    ring


/-- The union of the rescaled base planes (the deleted set of `mdlV`). -/
noncomputable def whL (P : Params) (y : H) (s : ℝ) : Set E7 := ⋃ Q ∈ mdlLall P y s, (Q : Set E7)

theorem whx_famIJ_ne (f : Fin 4) : (famIJ f).1 ≠ (famIJ f).2 := by
  fin_cases f <;> simp [famIJ]

theorem whx_lower_pl (P : Params) (y0 y' : H) (s : ℝ) (hs : 0 < s) (p : E7) (hb : WhBase P y0 y' s p)
    (f : Fin 4) (m n : ℤ) (pl : PlaneIdx)
    (hpl : (f = 0 ∧ pl.F = Fam.F0 ∧ pl.a = 2 * m ∧ pl.b = 2 * n) ∨ (f = 1 ∧ pl.F = Fam.F3 ∧ pl.a = 2 * m ∧ pl.b = 2 * n) ∨
      (f = 2 ∧ pl.F = Fam.F1 ∧ pl.a = 2 * m ∧ pl.b = -(2 * n)) ∨ (f = 3 ∧ pl.F = Fam.F2 ∧ pl.a = 2 * n ∧ pl.b = 2 * m)) :
    s * infDist p (whL P y0 s) ≤ rPlane P.L2 P.L3 P.LT pl y' := by
  obtain ⟨α, β, hQ, hX⟩ := whx_X12 P y0 y' s hs p hb f m n pl hpl
  obtain ⟨z, hz, hd⟩ := whx_cyl_dist_le p (whx_famIJ_ne f) α β
  have hzL : z ∈ whL P y0 s := by
    simp only [whL, Set.mem_iUnion]
    exact ⟨bplane P y0 s f m n, ⟨(f, m, n), rfl⟩, by rw [hQ]; exact hz⟩
  have h1 : infDist p (whL P y0 s) ≤ ‖p - z‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hzL
  calc s * infDist p (whL P y0 s) ≤ s * ‖p - z‖ := by gcongr
    _ ≤ rPlane P.L2 P.L3 P.LT pl y' := by
      unfold rPlane
      refine whx_sqrt_ge _ _ _ _ (by positivity) ?_
      rw [hX, mul_pow, hd]

theorem whx_lower (P : Params) (y0 y' : H) (s : ℝ) (hs : 0 < s) (p : E7) (hb : WhBase P y0 y' s p) :
    s * infDist p (whL P y0 s) ≤ rmin P.L2 P.L3 P.LT y' := by
  refine le_ciInf (fun pl => ?_)
  have ha : pl.a % 2 = 0 := pl.par.1
  have hb' : pl.b % 2 = 0 := pl.par.2.1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, pl.a = 2 * m := ⟨pl.a / 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, pl.b = 2 * n := ⟨pl.b / 2, by omega⟩
  cases hF : pl.F with
  | F0 => exact whx_lower_pl P y0 y' s hs p hb 0 m n pl (Or.inl ⟨rfl, hF, hm, hn⟩)
  | F3 => exact whx_lower_pl P y0 y' s hs p hb 1 m n pl (Or.inr (Or.inl ⟨rfl, hF, hm, hn⟩))
  | F1 => exact whx_lower_pl P y0 y' s hs p hb 2 m (-n) pl (Or.inr (Or.inr (Or.inl ⟨rfl, hF, hm, by rw [hn]; ring⟩)))
  | F2 => exact whx_lower_pl P y0 y' s hs p hb 3 n m pl (Or.inr (Or.inr (Or.inr ⟨rfl, hF, hm, hn⟩)))

theorem whx_upper_pl (P : Params) (y0 y' : H) (s : ℝ) (hs : 0 < s) (p : E7) (hb : WhBase P y0 y' s p)
    (f : Fin 4) (m n : ℤ) (z : E7) (hz : z ∈ (bplane P y0 s f m n : Set E7)) :
    ∃ pl : PlaneIdx, rPlane P.L2 P.L3 P.LT pl y' ≤ s * ‖p - z‖ + P.LT := by
  have hLT := P.LT_pos.le
  have key : ∀ (pl : PlaneIdx), ((f = 0 ∧ pl.F = Fam.F0 ∧ pl.a = 2 * m ∧ pl.b = 2 * n) ∨ (f = 1 ∧ pl.F = Fam.F3 ∧ pl.a = 2 * m ∧ pl.b = 2 * n) ∨
      (f = 2 ∧ pl.F = Fam.F1 ∧ pl.a = 2 * m ∧ pl.b = -(2 * n)) ∨ (f = 3 ∧ pl.F = Fam.F2 ∧ pl.a = 2 * n ∧ pl.b = 2 * m)) →
      |(Xpl P.L2 P.L3 P.LT pl y').2.2| ≤ P.LT → rPlane P.L2 P.L3 P.LT pl y' ≤ s * ‖p - z‖ + P.LT := by
    intro pl hpl h3
    obtain ⟨α, β, hQ, hX⟩ := whx_X12 P y0 y' s hs p hb f m n pl hpl
    rw [hQ] at hz
    have hd := whx_cyl_dist_ge p z (whx_famIJ_ne f) hz
    unfold rPlane
    refine whx_sqrt_le _ _ _ _ _ (by positivity) hLT ?_ h3
    rw [hX, mul_pow]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg s)
  have hq := fun (F : Fam) (a b : ℤ) (ha : a % 2 = 0) (hb' : b % 2 = 0) =>
    whx_pl_c F a b ha hb' P.L2 P.L3 P.LT hLT y'
  fin_cases f
  · obtain ⟨pl, hF, ha, hb', h3⟩ := hq Fam.F0 (2 * m) (2 * n) (by omega) (by omega)
    exact ⟨pl, key pl (Or.inl ⟨rfl, hF, ha, hb'⟩) h3⟩
  · obtain ⟨pl, hF, ha, hb', h3⟩ := hq Fam.F3 (2 * m) (2 * n) (by omega) (by omega)
    exact ⟨pl, key pl (Or.inr (Or.inl ⟨rfl, hF, ha, hb'⟩)) h3⟩
  · obtain ⟨pl, hF, ha, hb', h3⟩ := hq Fam.F1 (2 * m) (-(2 * n)) (by omega) (by omega)
    exact ⟨pl, key pl (Or.inr (Or.inr (Or.inl ⟨rfl, hF, ha, hb'⟩))) h3⟩
  · obtain ⟨pl, hF, ha, hb', h3⟩ := hq Fam.F2 (2 * n) (2 * m) (by omega) (by omega)
    exact ⟨pl, key pl (Or.inr (Or.inr (Or.inr ⟨rfl, hF, ha, hb'⟩))) h3⟩

theorem whx_L_nonempty (P : Params) (y : H) (s : ℝ) : (whL P y s).Nonempty := by
  obtain ⟨z, hz, -⟩ := whx_cyl_dist_le (0 : E7) (whx_famIJ_ne 0) ((P.L2 * (2 * ((0 : ℤ) : ℝ)) - P.L2 * y.y4) / s)
    ((P.L3 * (2 * ((0 : ℤ) : ℝ)) - P.L3 * y.y5) / s)
  refine ⟨z, ?_⟩
  simp only [whL, Set.mem_iUnion]
  exact ⟨bplane P y s 0 0 0, ⟨(0, 0, 0), rfl⟩, by rw [whx_bplane0]; exact hz⟩

theorem whx_upper (P : Params) (y0 y' : H) (s : ℝ) (hs : 0 < s) (p : E7) (hb : WhBase P y0 y' s p) :
    rmin P.L2 P.L3 P.LT y' ≤ s * infDist p (whL P y0 s) + P.LT := by
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  have hlt : infDist p (whL P y0 s) < infDist p (whL P y0 s) + η / s := by
    have : 0 < η / s := by positivity
    linarith
  obtain ⟨z, hzL, hzd⟩ := (infDist_lt_iff (whx_L_nonempty P y0 s)).1 hlt
  simp only [whL, Set.mem_iUnion] at hzL
  obtain ⟨Q, ⟨⟨f, m, n⟩, rfl⟩, hz⟩ := hzL
  obtain ⟨pl, hpl⟩ := whx_upper_pl P y0 y' s hs p hb f m n z hz
  have h1 : rmin P.L2 P.L3 P.LT y' ≤ rPlane P.L2 P.L3 P.LT pl y' := rmin_le_rPlane _ _ _ _ _
  have h2 : s * ‖p - z‖ ≤ s * (infDist p (whL P y0 s) + η / s) := by
    rw [← dist_eq_norm]; gcongr
  have h3 : s * (infDist p (whL P y0 s) + η / s) = s * infDist p (whL P y0 s) + η := by
    field_simp
  linarith


/-- The union of the cluster planes (the deleted set of `mdlIV`). -/
noncomputable def whLcl (P : Params) (y : H) (s W : ℝ) : Set E7 := ⋃ Q ∈ mdlLcl P y s W, (Q : Set E7)

theorem whLcl_subset (P : Params) (y : H) (s W : ℝ) : whLcl P y s W ⊆ whL P y s := by
  intro z hz
  simp only [whLcl, whL, Set.mem_iUnion] at hz ⊢
  obtain ⟨Q, hQ, hz⟩ := hz
  exact ⟨Q, hQ.1, hz⟩

theorem whx_cl_nonempty (P : Params) (y : H) (s W : ℝ) (h0 : infDist (0 : E7) (whL P y s) ≤ 1) (hW : 2 ≤ W) :
    (whLcl P y s W).Nonempty := by
  have hlt : infDist (0 : E7) (whL P y s) < 2 := by linarith
  obtain ⟨z, hzL, hzd⟩ := (infDist_lt_iff (whx_L_nonempty P y s)).1 hlt
  simp only [whL, Set.mem_iUnion] at hzL
  obtain ⟨Q, hQ, hz⟩ := hzL
  refine ⟨z, ?_⟩
  simp only [whLcl, Set.mem_iUnion]
  refine ⟨Q, ⟨hQ, z, hz, ?_⟩, hz⟩
  rw [mem_closedBall_zero_iff, ← dist_zero_right]
  rw [dist_comm] at hzd
  linarith

theorem whx_cl_eq (P : Params) (y : H) (s W : ℝ) (p : E7) (h0 : infDist (0 : E7) (whL P y s) ≤ 1)
    (hp : 2 * ‖p‖ + 2 ≤ W) : infDist p (whLcl P y s W) = infDist p (whL P y s) := by
  have hW : 2 ≤ W := by linarith [norm_nonneg p]
  have hne := whx_cl_nonempty P y s W h0 hW
  refine le_antisymm ?_ (infDist_le_infDist_of_subset (whLcl_subset P y s W) hne)
  have h1 : infDist p (whL P y s) ≤ ‖p‖ + 1 := by
    have := infDist_le_infDist_add_dist (x := p) (y := (0 : E7)) (s := whL P y s)
    rw [dist_zero_right] at this
    linarith
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  set η' : ℝ := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  have hlt : infDist p (whL P y s) < infDist p (whL P y s) + η' := by linarith
  obtain ⟨z, hzL, hzd⟩ := (infDist_lt_iff (whx_L_nonempty P y s)).1 hlt
  simp only [whL, Set.mem_iUnion] at hzL
  obtain ⟨Q, hQ, hz⟩ := hzL
  have hzn : ‖z‖ ≤ W := by
    have : ‖z‖ ≤ ‖p‖ + dist p z := by
      have := norm_le_norm_add_norm_sub' z p
      rw [dist_eq_norm, norm_sub_rev]
      linarith
    have h2 : η' ≤ 1 := min_le_right _ _
    nlinarith
  have hzcl : z ∈ whLcl P y s W := by
    simp only [whLcl, Set.mem_iUnion]
    exact ⟨Q, ⟨hQ, z, hz, by rw [mem_closedBall_zero_iff]; exact hzn⟩, hz⟩
  have h3 : infDist p (whLcl P y s W) ≤ dist p z := infDist_le_dist_of_mem hzcl
  have h4 : η' ≤ η := min_le_left _ _
  linarith

end Approx
end EinsteinSmallDiameter
