import EinsteinSmallDiameter.Construction.PrequantumEngineAGP
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Flux node, part 3: the planes as level sets, and general position of the cone apex

Each plane `plane F a b d` is the level set `{y : ℓ(y) = k}` of a surjective
linear map `ℓ = ellL F a b : ℝ⁶ → ℝ³` (`mem_plane_iff`), and at points of the plane the transverse volume is
`T_F = ± det ∘ ℓ` (`TF_eq_det`). Consequently, for a tetrahedron `[c, p, q, r]` and a plane, with
`γ = ℓ(c) − k`, `a_v = ℓ(v) − k`: an interior hit is transverse iff `det(a_p, a_q, a_r) ≠ 0` (independent of `c`),
and an apex `c` is bad (boundary hit, or non-transverse hit) only if `γ` lies in one of finitely many proper linear
subspaces of `ℝ³` (`bad_apex_mem`). So the bad apexes of one (triangle, plane) pair form a finite union of proper affine
subspaces of `ℝ⁶`, a null set; over the countably many pairs, still null (`ae_goodApex`). This needs neither Sard nor images of
lower-dimensional pieces.

* `exists_goodApex`: in every nonempty open set of `H` there is an apex in general position for any finite
  list of triangles of `H°` — closedness of the chain is irrelevant, degenerate triangles are allowed.
* `exists_transverse_apex'`: the statement of `exists_transverse_apex` (`PrequantumAnalytic.lean`).
* `engineA_exists_apex'`: the statement of `engineA_exists_apex` (`PrequantumEngineAGP.lean`), from the same
  lemma with segments as degenerate triangles `(a, b, b)`: one general-position lemma serves both.

Checks (exact: `TF = sgnF·det(ℓ ·)` on the
plane, plane = `{ℓ = k}`, `det[a_i − γ](1 − σ) = det A` at a hit).
-/

open MeasureTheory

namespace EinsteinSmallDiameter.Construction.PrequantumCert.Flux

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.PrequantumCert

/-- The coordinate vector `(y¹, …, y⁶)` of a point of `H` (as in `vsub`). -/
def crd (y : H) : Fin 6 → ℝ := ![y.y1, y.y2, y.y3, y.y4, y.y5, y.y6]

/-- The linear map `ℓ` of the plane `plane F a b d` (it depends on `a, b` only): `F0: (v⁴, v⁵, v⁶)`,
`F3: (v², v³, v⁶ − a v⁵ − b v⁴)`, `F1: (v¹ − a v³, v², v⁵)`, `F2: (v¹ − b v⁵, v³, v⁴)` (1-based coordinates). This is `engineA_planeT`
(PrequantumEngineAGP) up to a cyclic (even) permutation of the components for `F1, F2`; the order here makes
`TF_eq_det` hold with the signs `sgnF`. -/
def ellV (F : Fam) (a b : ℤ) (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  match F with
  | Fam.F0 => ![v 3, v 4, v 5]
  | Fam.F3 => ![v 1, v 2, v 5 - a * v 4 - b * v 3]
  | Fam.F1 => ![v 0 - a * v 2, v 1, v 4]
  | Fam.F2 => ![v 0 - b * v 4, v 2, v 3]

/-- `ℓ` as a linear map. -/
def ellL (F : Fam) (a b : ℤ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := ellV F a b
  map_add' u v := by cases F <;> ext i <;> fin_cases i <;> simp [ellV] <;> ring
  map_smul' s v := by cases F <;> ext i <;> fin_cases i <;> simp [ellV] <;> ring

/-- The value `k` of `ℓ` on the plane `plane F a b d`. -/
def kP (F : Fam) (a b d : ℤ) : Fin 3 → ℝ :=
  match F with
  | Fam.F0 => ![a, b, d]
  | Fam.F3 => ![a, b, d]
  | Fam.F1 => ![d, a, b]
  | Fam.F2 => ![d, a, b]

/-- The sign relating `T_F` and `det ∘ ℓ` (`TF_eq_det`). -/
def sgnF : Fam → ℝ
  | Fam.F0 => 1
  | Fam.F3 => 1
  | Fam.F1 => -1
  | Fam.F2 => -1

/-- `det` of three vectors of `ℝ³` (rows). -/
noncomputable def det3v (x y z : Fin 3 → ℝ) : ℝ := Matrix.det (Matrix.of ![x, y, z])

/-- `γ(y) = ℓ(y) − k`: the plane is its zero set. -/
def gamP (F : Fam) (a b d : ℤ) (y : H) : Fin 3 → ℝ := ellL F a b (crd y) - kP F a b d

theorem vsub_eq_crd (q p : H) : vsub q p = crd q - crd p := by
  ext i; fin_cases i <;> rfl

/-! ### The planes as level sets -/

/-- **P1.** `plane F a b d = {ℓ = k}`. Proof plan: `cases F`, unfold `plane`, `ellV`, `kP`,
`funext_iff`/`Fin.forall_fin_succ`, `constructor` and `linarith` (model: `engineA_mem_plane_iff`). -/
theorem mem_plane_iff (F : Fam) (a b d : ℤ) (y : H) : y ∈ plane F a b d ↔ gamP F a b d y = 0 := by
  have h3 : ∀ x : Fin 3 → ℝ, x = 0 ↔ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
    intro x; constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2, h3⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
  rw [h3]
  cases F <;> simp [plane, gamP, ellL, ellV, kP, crd, sub_eq_zero] <;>
    (try first
      | (intro _ _; constructor <;> intro h <;> linarith)
      | (constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith))

/-- **P2.** At a point of the plane, `T_F(u, v, w) = sgnF · det(ℓu, ℓv, ℓw)`. Proof plan:
`cases F`, unfold `TF`, `det3`, `etaAt`, `ellV`, use the plane equations for `y`, `Matrix.det_fin_three`, `ring`.
-/
theorem TF_eq_det {F : Fam} {a b d : ℤ} {y : H} (hy : y ∈ plane F a b d) (u v w : Fin 6 → ℝ) :
    TF F y u v w = sgnF F * det3v (ellL F a b u) (ellL F a b v) (ellL F a b w) := by
  cases F <;> simp only [plane, Set.mem_ofPred_eq] at hy
  · simp [TF, det3, etaAt, det3v, ellL, ellV, sgnF, Matrix.det_fin_three]; ring
  · obtain ⟨h1, h2, h3⟩ := hy
    simp [TF, det3, etaAt, det3v, ellL, ellV, sgnF, Matrix.det_fin_three, h1, h2]; ring
  · obtain ⟨h1, h2, h3⟩ := hy
    simp [TF, det3, etaAt, det3v, ellL, ellV, sgnF, Matrix.det_fin_three, h1, h2]; ring
  · obtain ⟨h1, h2, h3⟩ := hy
    simp [TF, det3, etaAt, det3v, ellL, ellV, sgnF, Matrix.det_fin_three, h1, h2]; ring

/-- `T_F` vanishes when two arguments coincide (`det3` of a matrix with two equal columns). -/
theorem TF_self23 (F : Fam) (y : H) (u v : Fin 6 → ℝ) : TF F y u v v = 0 := by
  cases F <;> simp [TF, det3, Matrix.det_fin_three]

/-- The affine combination `affComb3` in the coordinates `crd`. -/
theorem crd_affComb3 (c p q r : H) (s t u : ℝ) :
    crd (affComb3 c p q r s t u) = crd c + s • (crd p - crd c) + t • (crd q - crd c) + u • (crd r - crd c) := by
  ext i; fin_cases i <;> simp [crd, affComb3]

/-- `γ` along the tetrahedron parametrisation is affine. -/
theorem fa_gamP_affComb3 (F : Fam) (a b d : ℤ) (c p q r : H) (s t u : ℝ) :
    gamP F a b d (affComb3 c p q r s t u) = gamP F a b d c + s • ellL F a b (vsub p c) +
      t • ellL F a b (vsub q c) + u • ellL F a b (vsub r c) := by
  simp only [gamP, crd_affComb3, vsub_eq_crd, map_add, map_smul, map_sub]
  module

/-- **U: a transverse tetrahedron meets a plane in at most one point**, also for parameters outside
the simplex. If `affComb3 c p q r` at the parameters `z` and `z'` lies on the plane and `T_F` at the first point is
nonzero on the edges, then `z = z'`. Proof plan: `γ` is affine along the parametrisation (`crd_affComb3`,
`map_add`, `map_smul`), so `0 = γ(y) − γ(y') = M(z − z')` with `M` the matrix of columns `ℓ(v − c)`;
`det M ≠ 0` by `TF_eq_det` (`sgnF ≠ 0`, `vsub_eq_crd`); `Matrix.eq_zero_of_mulVec_eq_zero`. -/
theorem plane_param_unique {c p q r : H} {F : Fam} {a b d : ℤ} {z z' : Fin 3 → ℝ}
    (hz : affComb3 c p q r (z 0) (z 1) (z 2) ∈ plane F a b d)
    (hz' : affComb3 c p q r (z' 0) (z' 1) (z' 2) ∈ plane F a b d)
    (hT : TF F (affComb3 c p q r (z 0) (z 1) (z 2)) (vsub p c) (vsub q c) (vsub r c) ≠ 0) : z = z' := by
  rw [TF_eq_det hz] at hT
  have hdet : det3v (ellL F a b (vsub p c)) (ellL F a b (vsub q c)) (ellL F a b (vsub r c)) ≠ 0 :=
    fun h => hT (by rw [h, mul_zero])
  have h1 := (mem_plane_iff _ _ _ _ _).1 hz
  have h2 := (mem_plane_iff _ _ _ _ _).1 hz'
  rw [fa_gamP_affComb3] at h1 h2
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.transpose (Matrix.of ![ellL F a b (vsub p c), ellL F a b (vsub q c),
    ellL F a b (vsub r c)]) with hM
  have hMd : M.det ≠ 0 := by
    rw [hM, Matrix.det_transpose]; exact hdet
  have : M.mulVec (z - z') = 0 := by
    ext i
    have := congrFun (h1.trans h2.symm) i
    simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this ⊢
    linarith
  exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hMd this)

/-! ### Bad apexes -/

/-- The proper subspaces of `ℝ³` in which `γ(c)` lies for a bad apex `c` of the triangle `(p, q, r)` and the plane:
the spans of two of `γ(p), γ(q), γ(r)`, and the span of all three when they are linearly dependent. -/
noncomputable def badSpaces (F : Fam) (a b d : ℤ) (p q r : H) : List (Submodule ℝ (Fin 3 → ℝ)) :=
  let ap := gamP F a b d p
  let aq := gamP F a b d q
  let ar := gamP F a b d r
  [Submodule.span ℝ {aq, ar}, Submodule.span ℝ {ap, ar}, Submodule.span ℝ {ap, aq}] ++
    (if det3v ap aq ar = 0 then [Submodule.span ℝ {ap, aq, ar}] else [])

/-- Two vectors span a proper subspace of `ℝ³`. -/
theorem fa_span_pair_ne_top (x y : Fin 3 → ℝ) : Submodule.span ℝ {x, y} ≠ ⊤ := by
  intro h
  have h1 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset (Fin 3 → ℝ))
  have h2 : ((({x, y} : Finset (Fin 3 → ℝ))) : Set (Fin 3 → ℝ)) = {x, y} := by simp
  rw [h2, Set.finrank, h, finrank_top] at h1
  have := Finset.card_le_two (a := x) (b := y)
  simp at h1
  omega

/-- Three vectors with `det = 0` span a proper subspace of `ℝ³`. -/
theorem fa_span_triple_ne_top (x y z : Fin 3 → ℝ) (hd : det3v x y z = 0) :
    Submodule.span ℝ {x, y, z} ≠ ⊤ := by
  intro h
  have hli : LinearIndependent ℝ ![x, y, z] := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have : Set.range ![x, y, z] = {x, y, z} := by
        ext w; simp; tauto
      rw [this, h]
    · simp
  have := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![x, y, z])).1 hli
  rw [Matrix.isUnit_iff_isUnit_det] at this
  simp [det3v] at hd
  exact (hd ▸ this).ne_zero rfl |>.elim

/-- The bad subspaces are proper (`finrank_span_le_card` gives dimension `≤ 2 < 3` for two
vectors; for three vectors with `det = 0` they are linearly dependent, so the span has dimension `≤ 2`:
`Matrix.det_ne_zero_of_…`/`LinearIndependent` via `Matrix.linearIndependent_rows_iff_isUnit`). -/
theorem badSpaces_ne_top {F : Fam} {a b d : ℤ} {p q r : H} :
    ∀ W ∈ badSpaces F a b d p q r, W ≠ ⊤ := by
  intro W hW
  simp only [badSpaces, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hW
  rcases hW with (rfl | rfl | rfl) | hW
  · exact fa_span_pair_ne_top _ _
  · exact fa_span_pair_ne_top _ _
  · exact fa_span_pair_ne_top _ _
  · split_ifs at hW with hd
    · simp at hW; subst hW; exact fa_span_triple_ne_top _ _ _ hd
    · simp at hW

/-- `ℓ(v − c) = γ(v) − γ(c)`. -/
theorem fa_ell_vsub (F : Fam) (a b d : ℤ) (p c : H) :
    ellL F a b (vsub p c) = gamP F a b d p - gamP F a b d c := by
  simp only [gamP, vsub_eq_crd, map_sub]; abel

/-- At a hit, `(1 − σ)·det(γp − γc, γq − γc, γr − γc) = det(γp, γq, γr)`. -/
theorem fa_det_identity (g ap aq ar : Fin 3 → ℝ) (s t u : ℝ) (hσ : 1 - (s + t + u) ≠ 0)
    (E : g + s • (ap - g) + t • (aq - g) + u • (ar - g) = 0) :
    (1 - (s + t + u)) * det3v (ap - g) (aq - g) (ar - g) = det3v ap aq ar := by
  have hg : ∀ i, g i = -(s * ap i + t * aq i + u * ar i) / (1 - (s + t + u)) := by
    intro i
    have := congrFun E i
    simp at this
    rw [eq_div_iff hσ]; linarith
  simp only [det3v, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Pi.sub_apply, Matrix.head_cons, Matrix.tail_cons]
  rw [hg 0, hg 1, hg 2]
  field_simp
  ring

/-- At a hit, `γ(c) = −(sγp + tγq + uγr)/(1 − σ)`. -/
theorem fa_g_eq (g ap aq ar : Fin 3 → ℝ) (s t u : ℝ) (hσ : 1 - (s + t + u) ≠ 0)
    (E : g + s • (ap - g) + t • (aq - g) + u • (ar - g) = 0) :
    g = (-s / (1 - (s + t + u))) • ap + (-t / (1 - (s + t + u))) • aq + (-u / (1 - (s + t + u))) • ar := by
  ext i
  have := congrFun E i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, eq_div_iff hσ]
  linear_combination this

/-- **`bad_apex_mem'` with the parity hypothesis `F.par a b d`** (the statement is false without
it: a plane with non-admissible labels through a degenerate triangle of `H°` need not avoid `H°`). The hypothesis
`hpar` is used only to exclude the boundary hit `σ = 1`, which lies in `triSet p q r ⊆ H°`. -/
theorem bad_apex_mem' {p q r : H} (hT : triSet p q r ⊆ Hcirc) {F : Fam} {a b d : ℤ} (hpar : F.par a b d)
    {c y : H} (hy : y ∈ tetSet c p q r) (hyP : y ∈ plane F a b d)
    (hbad : y ∉ tetOpen c p q r ∨ TF F y (vsub p c) (vsub q c) (vsub r c) = 0) :
    ∃ W ∈ badSpaces F a b d p q r, gamP F a b d c ∈ W := by
  obtain ⟨s, t, u, hs, ht, hu, hσ, rfl⟩ := hy
  have hE := (mem_plane_iff _ _ _ _ _).1 hyP
  rw [fa_gamP_affComb3, fa_ell_vsub F a b d p c, fa_ell_vsub F a b d q c, fa_ell_vsub F a b d r c] at hE
  have hσ1 : s + t + u ≠ 1 := by
    intro h1
    have hs1 : s = 1 - t - u := by linarith
    subst hs1
    refine hT ⟨t, u, ht, hu, by linarith, ?_⟩ ⟨F, a, b, d, hpar, hyP⟩
    ext <;> simp [affComb3, affComb] <;> ring
  have hk : 1 - (s + t + u) ≠ 0 := fun h => hσ1 (by linarith)
  have hg := fa_g_eq _ _ _ _ s t u hk hE
  rcases hbad with hnot | hTF
  · have h0 : s = 0 ∨ t = 0 ∨ u = 0 := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨s, t, u, hs.lt_of_ne' hcon.1, ht.lt_of_ne' hcon.2.1, hu.lt_of_ne' hcon.2.2,
        lt_of_le_of_ne hσ hσ1, rfl⟩
    rcases h0 with h0 | h0 | h0
    · refine ⟨Submodule.span ℝ {gamP F a b d q, gamP F a b d r}, by simp [badSpaces], ?_⟩
      rw [hg, h0]
      simp only [neg_zero, zero_div, zero_smul, zero_add]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · refine ⟨Submodule.span ℝ {gamP F a b d p, gamP F a b d r}, by simp [badSpaces], ?_⟩
      rw [hg, h0]
      simp only [neg_zero, zero_div, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · refine ⟨Submodule.span ℝ {gamP F a b d p, gamP F a b d q}, by simp [badSpaces], ?_⟩
      rw [hg, h0]
      simp only [neg_zero, zero_div, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [TF_eq_det hyP] at hTF
    have hsg : sgnF F ≠ 0 := by cases F <;> simp [sgnF]
    have hd0 : det3v (gamP F a b d p - gamP F a b d c) (gamP F a b d q - gamP F a b d c)
        (gamP F a b d r - gamP F a b d c) = 0 := by
      rw [fa_ell_vsub F a b d p c, fa_ell_vsub F a b d q c, fa_ell_vsub F a b d r c] at hTF
      exact (mul_eq_zero.1 hTF).resolve_left hsg
    have hdet := fa_det_identity _ _ _ _ s t u hk hE
    rw [hd0, mul_zero] at hdet
    have hdet' : det3v (gamP F a b d p) (gamP F a b d q) (gamP F a b d r) = 0 := hdet.symm
    refine ⟨Submodule.span ℝ {gamP F a b d p, gamP F a b d q, gamP F a b d r}, by simp [badSpaces, hdet'], ?_⟩
    rw [hg]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `ℓ` is onto `ℝ³`. -/
theorem fa_ellL_surj (F : Fam) (a b : ℤ) : Function.Surjective (ellL F a b) := by
  intro w
  cases F
  · refine ⟨![0, 0, 0, w 0, w 1, w 2], ?_⟩
    ext i; fin_cases i <;> simp [ellL, ellV]
  · refine ⟨![0, w 0, w 1, 0, 0, w 2], ?_⟩
    ext i; fin_cases i <;> simp [ellL, ellV]
  · refine ⟨![w 0, w 1, 0, 0, w 2, 0], ?_⟩
    ext i; fin_cases i <;> simp [ellL, ellV]
  · refine ⟨![w 0, 0, w 1, w 2, 0, 0], ?_⟩
    ext i; fin_cases i <;> simp [ellL, ellV]

/-- `crd` of `toE6.symm z` is the coordinate function of `z`. -/
theorem fa_crd_symm (z : E6) : crd (toE6.symm z) = ⇑z := by
  ext i; fin_cases i <;> rfl

/-- For a proper subspace `W` of `ℝ³`, the apexes with `γ(c) ∈ W` form a null set of `ℝ⁶`:
it is a proper affine subspace (the preimage of `W + k` under the surjective linear map `ℓ ∘ coordinates`;
surjectivity as in `engineA_planeT_surj`), `MeasureTheory.Measure.addHaar_affineSubspace`; the same pattern as the
proof of `engineA_exists_apex` (`engineA_bad_plane`). -/
theorem null_gam_mem (F : Fam) (a b d : ℤ) {W : Submodule ℝ (Fin 3 → ℝ)} (hW : W ≠ ⊤) :
    volume {z : E6 | gamP F a b d (toE6.symm z) ∈ W} = 0 := by
  obtain ⟨φ, hφ0, hWφ⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  set ψ : E6 →ₗ[ℝ] ℝ := (φ.comp (ellL F a b)).comp (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).toLinearMap with hψ
  have hψ0 : ψ ≠ 0 := by
    intro h
    apply hφ0
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, hv⟩ := fa_ellL_surj F a b w
    have := LinearMap.congr_fun h ((WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm v)
    simpa [hψ, hv] using this
  obtain ⟨z0, hz0⟩ : ∃ z0 : E6, ψ z0 = φ (kP F a b d) := by
    have : Function.Surjective ψ := by
      obtain ⟨z1, hz1⟩ : ∃ z1, ψ z1 ≠ 0 := by
        by_contra hc; push Not at hc; exact hψ0 (LinearMap.ext hc)
      intro t
      exact ⟨(t / ψ z1) • z1, by simp [map_smul]; field_simp⟩
    exact this _
  let A : AffineSubspace ℝ E6 := AffineSubspace.mk' z0 (LinearMap.ker ψ)
  have hA : A ≠ ⊤ := by
    intro h
    have hd : A.direction = ⊤ := by rw [h]; simp
    rw [AffineSubspace.direction_mk'] at hd
    exact hψ0 (LinearMap.ext fun z => by have : z ∈ LinearMap.ker ψ := hd ▸ Submodule.mem_top; simpa using this)
  refine measure_mono_null (fun z hz => ?_) (Measure.addHaar_affineSubspace volume A hA)
  simp only [Set.mem_ofPred_eq, gamP, fa_crd_symm] at hz
  have h1 := hWφ hz
  rw [LinearMap.mem_ker, map_sub] at h1
  show z ∈ (A : Set E6)
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hz0]
  have : ψ z = φ (ellL F a b ⇑z) := rfl
  rw [this]; linarith

/-- An apex `c` in general position for the chain `S`: every plane point of every closed tetrahedron `[c, T]`
is interior and transverse. -/
def GoodApex (c : H) (S : Chain2) : Prop :=
  ∀ i : Fin S.length, ∀ y ∈ tetSet c (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2,
    ∀ (F : Fam) (a b d : ℤ), F.par a b d → y ∈ plane F a b d →
      y ∈ tetOpen c (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2 ∧
      TF F y (vsub (S.get i).2.1 c) (vsub (S.get i).2.2.1 c) (vsub (S.get i).2.2.2 c) ≠ 0

/-- **Lemma (assembly of `bad_apex_mem`, `null_gam_mem`, `badSpaces_ne_top`).** Almost every apex is in
general position: the bad set is contained in the countable union, over `i : Fin S.length`, labels
`(F, a, b, d) : Fam × ℤ × ℤ × ℤ` and `W ∈ badSpaces`, of the null sets of `null_gam_mem`
(`measure_iUnion_null`, `Set.Countable`/`Encodable` index; `ae_iff`). -/
theorem ae_goodApex {S : Chain2} (hSH : S.InHcirc) : ∀ᵐ z : E6, GoodApex (toE6.symm z) S := by
  classical
  have := engineA_gp_countableFam
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ (i : Fin S.length) (k : Fam × ℤ × ℤ × ℤ),
    ⋃ W ∈ badSpaces k.1 k.2.1 k.2.2.1 k.2.2.2 (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2,
      {z : E6 | gamP k.1 k.2.1 k.2.2.1 k.2.2.2 (toE6.symm z) ∈ W}) ?_ ?_
  · intro z hz
    simp only [Set.mem_ofPred_eq, GoodApex, not_forall] at hz
    obtain ⟨i, y, hy, F, a, b, d, hpar, hyP, hnot⟩ := hz
    have hT := hSH (S.get i) (List.get_mem _ _)
    obtain ⟨W, hW, hzW⟩ := bad_apex_mem' hT hpar hy hyP (by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨hcon.1, hcon.2⟩)
    simp only [Set.mem_iUnion]
    exact ⟨i, (F, a, b, d), W, hW, hzW⟩
  · refine (measure_iUnion_null_iff).2 fun i => (measure_iUnion_null_iff).2 fun k => ?_
    refine (measure_biUnion_null_iff (List.finite_toSet _).countable).2 fun W hW => ?_
    exact null_gam_mem _ _ _ _ (badSpaces_ne_top W hW)

/-- **General position**: every nonempty open subset of `H` contains an apex in general position for `S`. -/
theorem exists_goodApex {S : Chain2} (hSH : S.InHcirc) {V : Set H} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ c ∈ V, GoodApex c S := by
  have hV' : IsOpen (toE6.symm ⁻¹' V) := hV.preimage continuous_toE6_symm
  have hne' : (toE6.symm ⁻¹' V).Nonempty := by
    obtain ⟨y, hy⟩ := hne; exact ⟨toE6 y, by simpa using hy⟩
  have hpos : volume (toE6.symm ⁻¹' V) ≠ 0 := (hV'.measure_pos volume hne').ne'
  by_contra hcon
  push Not at hcon
  apply hpos
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (ae_goodApex hSH))
  exact hcon _ hz

/-- Coordinatewise bound on a convex-type combination. -/
theorem fa_abs_comb (cj pj qj rj s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hσ : s + t + u ≤ 1) :
    |cj + s * (pj - cj) + t * (qj - cj) + u * (rj - cj)| ≤ |cj| + |pj| + |qj| + |rj| := by
  have h1 := abs_nonneg cj; have h2 := abs_nonneg pj; have h3 := abs_nonneg qj; have h4 := abs_nonneg rj
  have e : cj + s * (pj - cj) + t * (qj - cj) + u * (rj - cj) = (1 - (s + t + u)) * cj + s * pj + t * qj + u * rj := by
    ring
  rw [e]
  have k : 0 ≤ 1 - (s + t + u) := by linarith
  calc _ ≤ |(1 - (s + t + u)) * cj + s * pj + t * qj| + |u * rj| := abs_add_le _ _
    _ ≤ |(1 - (s + t + u)) * cj + s * pj| + |t * qj| + |u * rj| := by gcongr; exact abs_add_le _ _
    _ ≤ |(1 - (s + t + u)) * cj| + |s * pj| + |t * qj| + |u * rj| := by gcongr; exact abs_add_le _ _
    _ = (1 - (s + t + u)) * |cj| + s * |pj| + t * |qj| + u * |rj| := by
        simp only [abs_mul, abs_of_nonneg k, abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg hu]
    _ ≤ _ := by nlinarith [mul_nonneg k h1, mul_nonneg hs h2, mul_nonneg ht h3, mul_nonneg hu h4]

/-- A tetrahedron is bounded. -/
theorem fa_tet_bound (c p q r : H) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ tetSet c p q r,
    |y.y1| ≤ B ∧ |y.y2| ≤ B ∧ |y.y3| ≤ B ∧ |y.y4| ≤ B ∧ |y.y5| ≤ B ∧ |y.y6| ≤ B := by
  refine ⟨(|c.y1| + |p.y1| + |q.y1| + |r.y1|) + (|c.y2| + |p.y2| + |q.y2| + |r.y2|) +
    (|c.y3| + |p.y3| + |q.y3| + |r.y3|) + (|c.y4| + |p.y4| + |q.y4| + |r.y4|) +
    (|c.y5| + |p.y5| + |q.y5| + |r.y5|) + (|c.y6| + |p.y6| + |q.y6| + |r.y6|), by positivity, ?_⟩
  rintro y ⟨s, t, u, hs, ht, hu, hσ, rfl⟩
  have y1 := fa_abs_comb c.y1 p.y1 q.y1 r.y1 s t u hs ht hu hσ
  have y2 := fa_abs_comb c.y2 p.y2 q.y2 r.y2 s t u hs ht hu hσ
  have y3 := fa_abs_comb c.y3 p.y3 q.y3 r.y3 s t u hs ht hu hσ
  have y4 := fa_abs_comb c.y4 p.y4 q.y4 r.y4 s t u hs ht hu hσ
  have y5 := fa_abs_comb c.y5 p.y5 q.y5 r.y5 s t u hs ht hu hσ
  have y6 := fa_abs_comb c.y6 p.y6 q.y6 r.y6 s t u hs ht hu hσ
  have := abs_nonneg c.y1; have := abs_nonneg p.y1; have := abs_nonneg q.y1; have := abs_nonneg r.y1
  have := abs_nonneg c.y2; have := abs_nonneg p.y2; have := abs_nonneg q.y2; have := abs_nonneg r.y2
  have := abs_nonneg c.y3; have := abs_nonneg p.y3; have := abs_nonneg q.y3; have := abs_nonneg r.y3
  have := abs_nonneg c.y4; have := abs_nonneg p.y4; have := abs_nonneg q.y4; have := abs_nonneg r.y4
  have := abs_nonneg c.y5; have := abs_nonneg p.y5; have := abs_nonneg q.y5; have := abs_nonneg r.y5
  have := abs_nonneg c.y6; have := abs_nonneg p.y6; have := abs_nonneg q.y6; have := abs_nonneg r.y6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [affComb3] <;> linarith

/-- Labels of a plane through a point with coordinates bounded by `B` are bounded by `⌈B + 2B²⌉`. -/
theorem fa_label_of_bound {B : ℝ} (hB0 : 0 ≤ B) {y : H} (b2 : |y.y2| ≤ B) (b3 : |y.y3| ≤ B) (b4 : |y.y4| ≤ B)
    (b5 : |y.y5| ≤ B) (b1 : |y.y1| ≤ B) (b6 : |y.y6| ≤ B) (F : Fam) (a b d : ℤ) (hyP : y ∈ plane F a b d) :
    |a| ≤ ⌈B + 2 * B * B⌉ ∧ |b| ≤ ⌈B + 2 * B * B⌉ ∧ |d| ≤ ⌈B + 2 * B * B⌉ := by
  have hprod : ∀ (m x : ℝ), |m| ≤ B → |x| ≤ B → |x * m| ≤ B * B := by
    intro m x hm hx
    rw [abs_mul]; exact mul_le_mul hx hm (abs_nonneg _) hB0
  have key : ∀ x : ℝ, |x| ≤ B + 2 * B * B → ∀ z : ℤ, (z : ℝ) = x → |z| ≤ ⌈B + 2 * B * B⌉ := by
    intro x hx z hz
    have hN : B + 2 * B * B ≤ (⌈B + 2 * B * B⌉ : ℝ) := Int.le_ceil _
    have : |(z : ℝ)| ≤ (⌈B + 2 * B * B⌉ : ℝ) := by rw [hz]; linarith
    exact_mod_cast this
  have hBB := mul_nonneg hB0 hB0
  have haB : ∀ x : ℝ, |x| ≤ B → |x| ≤ B + 2 * B * B := fun x hx => by linarith
  cases F <;> simp only [plane, Set.mem_ofPred_eq] at hyP
  · obtain ⟨h1, h2, h3⟩ := hyP
    exact ⟨key _ (haB _ b4) _ h1.symm, key _ (haB _ b5) _ h2.symm, key _ (haB _ b6) _ h3.symm⟩
  · obtain ⟨h1, h2, h3⟩ := hyP
    refine ⟨key _ (haB _ b2) _ h1.symm, key _ (haB _ b3) _ h2.symm, key _ ?_ _
      (by linarith : (d : ℝ) = y.y6 - a * y.y5 - b * y.y4)⟩
    have e5 := hprod (a : ℝ) y.y5 (by rw [← h1]; exact b2) b5
    have e4 := hprod (b : ℝ) y.y4 (by rw [← h2]; exact b3) b4
    have t1 := abs_sub (y.y6 - a * y.y5) (b * y.y4)
    have t2 := abs_sub y.y6 (a * y.y5)
    rw [mul_comm y.y5] at e5
    rw [mul_comm y.y4] at e4
    linarith
  · obtain ⟨h1, h2, h3⟩ := hyP
    refine ⟨key _ (haB _ b2) _ h1.symm, key _ (haB _ b5) _ h2.symm, key _ ?_ _
      (by linarith : (d : ℝ) = y.y1 - a * y.y3)⟩
    have e3 := hprod (a : ℝ) y.y3 (by rw [← h1]; exact b2) b3
    have t1 := abs_sub y.y1 (a * y.y3)
    rw [mul_comm y.y3] at e3
    linarith
  · obtain ⟨h1, h2, h3⟩ := hyP
    refine ⟨key _ (haB _ b3) _ h1.symm, key _ (haB _ b4) _ h2.symm, key _ ?_ _
      (by linarith : (d : ℝ) = y.y1 - b * y.y5)⟩
    have e5 := hprod (b : ℝ) y.y5 (by rw [← h2]; exact b4) b5
    have t1 := abs_sub y.y1 (b * y.y5)
    rw [mul_comm y.y5] at e5
    linarith

/-- Labels of planes meeting a tetrahedron are bounded. -/
theorem fa_label_bound (c p q r : H) : ∃ N : ℤ, ∀ y ∈ tetSet c p q r, ∀ (F : Fam) (a b d : ℤ),
    y ∈ plane F a b d → |a| ≤ N ∧ |b| ≤ N ∧ |d| ≤ N := by
  obtain ⟨B, hB0, hB⟩ := fa_tet_bound c p q r
  refine ⟨⌈B + 2 * B * B⌉, fun y hy F a b d hyP => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB y hy
  exact fa_label_of_bound hB0 b2 b3 b4 b5 b1 b6 F a b d hyP

/-- `Fam` is finite. -/
theorem fa_finite_fam : Finite Fam :=
  Finite.of_injective (fun F : Fam => match F with | Fam.F0 => (0 : Fin 4) | Fam.F3 => 1 | Fam.F1 => 2 | Fam.F2 => 3)
    (by intro a b h; cases a <;> cases b <;> simp at h ⊢)

/-- ** finitely many hits.** For an apex in general position the set of hits `(i, F, y)` is finite:
only finitely many labels have a plane meeting the bounded set `tetSet c Tᵢ` (the labels are integers bounded by
polynomials in the coordinates: e.g. `a = y⁴, b = y⁵, d = y⁶` for `F0`, `d = y⁶ − a y⁵ − b y⁴` for `F3`), and each plane
meets the tetrahedron in at most one point (`plane_param_unique`, transversality from `GoodApex`). -/
theorem finite_hits {c : H} {S : Chain2} (hg : GoodApex c S) :
    {h : Fin S.length × Fam × H | h.2.2 ∈ tetSet c (S.get h.1).2.1 (S.get h.1).2.2.1 (S.get h.1).2.2.2 ∧
      ∃ a b d : ℤ, h.2.1.par a b d ∧ h.2.2 ∈ plane h.2.1 a b d}.Finite := by
  classical
  have := fa_finite_fam
  choose N hN using fun i : Fin S.length => fa_label_bound c (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2
  let P : Fin S.length → Fam → ℤ × ℤ × ℤ → Set H := fun i F k =>
    {y | y ∈ tetSet c (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2 ∧ F.par k.1 k.2.1 k.2.2 ∧
      y ∈ plane F k.1 k.2.1 k.2.2}
  have hsub : ∀ i F k, (P i F k).Subsingleton := by
    intro i F k y hy y' hy'
    obtain ⟨⟨s, t, u, hs, ht, hu, hσ, rfl⟩, hpar, hyP⟩ := hy
    obtain ⟨⟨s', t', u', hs', ht', hu', hσ', rfl⟩, hpar', hyP'⟩ := hy'
    have hT := (hg i _ ⟨s, t, u, hs, ht, hu, hσ, rfl⟩ F k.1 k.2.1 k.2.2 hpar hyP).2
    have := plane_param_unique (z := ![s, t, u]) (z' := ![s', t', u']) hyP hyP' hT
    have e0 := congrFun this 0
    have e1 := congrFun this 1
    have e2 := congrFun this 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at e0 e1 e2
    rw [e0, e1, e2]
  let box : Fin S.length → Set (ℤ × ℤ × ℤ) := fun i =>
    Set.Icc (-N i) (N i) ×ˢ Set.Icc (-N i) (N i) ×ˢ Set.Icc (-N i) (N i)
  have hfin : Set.Finite (⋃ i : Fin S.length, ⋃ F : Fam, ⋃ k ∈ box i, (fun y => (i, F, y)) '' P i F k) :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun F => Set.Finite.biUnion
      ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))
      fun k _ => ((hsub i F k).finite).image _
  refine hfin.subset ?_
  rintro ⟨i, F, y⟩ ⟨hy, a, b, d, hpar, hyP⟩
  obtain ⟨ha, hb, hd⟩ := hN i y hy F a b d hyP
  simp only [Set.mem_iUnion]
  refine ⟨i, F, (a, b, d), ⟨?_, ?_, ?_⟩, y, ⟨hy, hpar, hyP⟩, rfl⟩
  · exact abs_le.1 ha
  · exact abs_le.1 hb
  · exact abs_le.1 hd

/-- An apex in general position has a transverse cone count (from `finite_hits`). -/
theorem coneCount_of_good {c : H} {S : Chain2} (hg : GoodApex c S) : ∃ n, ConeCount c S n := by
  classical
  set hs := (finite_hits hg).toFinset.toList with hhs
  refine ⟨_, hs, ?_, ?_, (finite_hits hg).toFinset.nodup_toList, rfl⟩
  · intro i y hy hyP
    obtain ⟨F, a, b, d, hpar, hyF⟩ := hyP
    exact ⟨F, by simpa [hhs] using ⟨hy, a, b, d, hpar, hyF⟩⟩
  · intro h hh
    have hh' : h.2.2 ∈ tetSet c (S.get h.1).2.1 (S.get h.1).2.2.1 (S.get h.1).2.2.2 ∧
        ∃ a b d : ℤ, h.2.1.par a b d ∧ h.2.2 ∈ plane h.2.1 a b d := by simpa [hhs] using hh
    obtain ⟨hy, a, b, d, hpar, hyP⟩ := hh'
    obtain ⟨h1, h2⟩ := hg h.1 h.2.2 hy h.2.1 a b d hpar hyP
    exact ⟨h1, ⟨a, b, d, hpar, hyP⟩, h2⟩

/-- **`exists_transverse_apex`** of `PrequantumAnalytic.lean`, same statement (from the lemmas above;
closedness of `S` is not used). -/
theorem _root_.EinsteinSmallDiameter.Construction.PrequantumCert.exists_transverse_apex' {S : Chain2}
    (hS : S.IsClosed) (hSH : S.InHcirc) : ∃ (c : H) (n : ℤ), ConeCount c S n := by
  obtain ⟨c, -, hc⟩ := exists_goodApex hSH isOpen_univ Set.univ_nonempty
  obtain ⟨n, hn⟩ := coneCount_of_good hc
  exact ⟨c, n, hn⟩

/-- `triSet a b b` is the segment `[a, b]`. -/
theorem affComb_degen (a b : H) (s t : ℝ) : affComb a b b s t = affComb a b b (s + t) 0 := by
  ext <;> simp [affComb] <;> ring

/-- `affComb c a b s t = affComb3 c a b b s t 0`. -/
theorem affComb_eq_affComb3 (c a b : H) (s t : ℝ) : affComb c a b s t = affComb3 c a b b s t 0 := by
  ext <;> simp [affComb, affComb3]

/-- **`engineA_exists_apex`** of `PrequantumEngineAGP.lean`, same statement, from the same general-position lemma
(a segment `[a, b]` is the degenerate triangle `(a, b, b)`; for it `T_F` vanishes on the edges (`TF_self23`), so a
good apex has no plane point at all on the triangle `[c, a, b]`). -/
theorem engineA_exists_apex' (l : List (H × H)) (hl : ∀ e ∈ l, SegInHcirc e.1 e.2) {V : Set H}
    (hV : IsOpen V) (hne : V.Nonempty) : ∃ c ∈ V, ∀ e ∈ l, triSet c e.1 e.2 ⊆ Hcirc := by
  set S : Chain2 := l.map fun e => ((1 : ℤ), e.1, e.2, e.2) with hS
  have hSH : S.InHcirc := by
    intro T hT
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hT
    rintro x ⟨s, t, hs, ht, hst, rfl⟩
    rw [affComb_degen]
    exact hl e he (s + t) (by linarith) hst
  obtain ⟨c, hcV, hc⟩ := exists_goodApex hSH hV hne
  refine ⟨c, hcV, fun e he => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_map_of_mem (f := fun e : H × H => ((1 : ℤ), e.1, e.2, e.2)) he)
  rintro x ⟨s, t, hs, ht, hst, rfl⟩
  intro hP
  obtain ⟨F, a, b, d, hpar, hxP⟩ := hP
  have hx : affComb c e.1 e.2 s t ∈ tetSet c (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2 := by
    rw [hi, affComb_eq_affComb3]
    exact ⟨s, t, 0, hs, ht, le_rfl, by linarith, rfl⟩
  have := (hc i _ hx F a b d hpar hxP).2
  rw [hi] at this
  exact this (TF_self23 _ _ _ _)

end EinsteinSmallDiameter.Construction.PrequantumCert.Flux
