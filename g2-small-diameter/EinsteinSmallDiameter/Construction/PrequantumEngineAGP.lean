import EinsteinSmallDiameter.Construction.PrequantumEngineAFlat
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Lemma A, general position and the cover

The only place where the geometry of the planes enters the construction of the bundle: cones from a generic apex
over finitely many segments of `H°` stay in `H°` (`engineA_exists_apex`), and `H°` is covered by countably many
balls whose centres see a base point `o` along a segment in `H°` (`engineA_exists_cover`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- Points of a triangle whose vertices lie in a ball lie in the ball (in the chart `toE6`). -/
theorem engineA_triSet_sub_ball {c q r : H} {β : E6} {ρ : ℝ} (hc : toE6 c ∈ Metric.ball β ρ)
    (hq : toE6 q ∈ Metric.ball β ρ) (hr : toE6 r ∈ Metric.ball β ρ) :
    ∀ x ∈ triSet c q r, toE6 x ∈ Metric.ball β ρ := by
  rintro x ⟨s, t, hs, ht, hst, rfl⟩
  rw [engineA_toE6_affComb]
  rw [Metric.mem_ball, dist_eq_norm] at hc hq hr ⊢
  set M := max (‖toE6 c - β‖) (max ‖toE6 q - β‖ ‖toE6 r - β‖)
  have hM : M < ρ := max_lt hc (max_lt hq hr)
  have h1 : ‖toE6 c - β‖ ≤ M := le_max_left _ _
  have h2 : ‖toE6 q - β‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ‖toE6 r - β‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have heq : toE6 c + s • (toE6 q - toE6 c) + t • (toE6 r - toE6 c) - β =
      (1 - s - t) • (toE6 c - β) + s • (toE6 q - β) + t • (toE6 r - β) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [heq]
  calc ‖(1 - s - t) • (toE6 c - β) + s • (toE6 q - β) + t • (toE6 r - β)‖
      ≤ ‖(1 - s - t) • (toE6 c - β)‖ + ‖s • (toE6 q - β)‖ + ‖t • (toE6 r - β)‖ := norm_add₃_le
    _ = (1 - s - t) * ‖toE6 c - β‖ + s * ‖toE6 q - β‖ + t * ‖toE6 r - β‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs,
          Real.norm_of_nonneg ht]
    _ ≤ (1 - s - t) * M + s * M + t * M := by
        gcongr
        linarith
    _ = M := by ring
    _ < ρ := hM

/-- A triangle with vertices in a ball contained in `U6` lies in `H°`. -/
theorem engineA_triSet_sub_Hcirc {c q r : H} {β : E6} {ρ : ℝ} (hB : Metric.ball β ρ ⊆ engineA_U6)
    (hc : toE6 c ∈ Metric.ball β ρ) (hq : toE6 q ∈ Metric.ball β ρ) (hr : toE6 r ∈ Metric.ball β ρ) :
    triSet c q r ⊆ Hcirc := fun x hx => by
  have := hB (engineA_triSet_sub_ball hc hq hr x hx)
  simpa [engineA_U6] using this

/-- A segment with end points in a ball contained in `U6` lies in `H°`. -/
theorem engineA_seg_of_ball {a b : H} {β : E6} {ρ : ℝ} (hB : Metric.ball β ρ ⊆ engineA_U6)
    (ha : toE6 a ∈ Metric.ball β ρ) (hb : toE6 b ∈ Metric.ball β ρ) : SegInHcirc a b := fun t h0 h1 =>
  engineA_triSet_sub_Hcirc hB ha hb hb ⟨t, 0, h0, le_rfl, by linarith, rfl⟩

open MeasureTheory Fam

/-- Bad apexes for one plane lie in a proper affine subspace: if `T : E → ℝ³` is a surjective linear map and the fibre
`T = v` misses the segment `[p, q]`, then the apexes `c` whose triangle `T(c, p, q)` meets the fibre lie in a proper
affine subspace (`T c` is an affine combination of `v, T p, T q`, which span at most a plane of `ℝ³`). -/
theorem engineA_gp_bad {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] (Fin 3 → ℝ)) (hT : Function.Surjective T) (v : Fin 3 → ℝ) (p q : E)
    (hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → T (s • p + (1 - s) • q) ≠ v) :
    ∃ S : AffineSubspace ℝ E, S ≠ ⊤ ∧ ∀ c : E, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      T (c + s • (p - c) + t • (q - c)) = v → c ∈ S := by
  let A : AffineSubspace ℝ (Fin 3 → ℝ) := affineSpan ℝ (Set.range ![v, T p, T q])
  have hA : A ≠ ⊤ := affineSpan_range_ne_top_of_card_le_finrank (k := ℝ) (ι := Fin 3) (by simp) _
  refine ⟨A.comap (T.toAffineMap), ?_, ?_⟩
  · intro h
    apply hA
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨y, rfl⟩ := hT z
    have : y ∈ A.comap T.toAffineMap := h ▸ AffineSubspace.mem_top _ _ _
    simpa [AffineSubspace.mem_comap] using this
  · intro c s t hs ht hst h
    rw [AffineSubspace.mem_comap]
    simp only [LinearMap.coe_toAffineMap]
    have hlt : s + t < 1 := by
      rcases hst.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        apply hseg s hs (by linarith)
        have : c + s • (p - c) + t • (q - c) = s • p + (1 - s) • q := by
          have : t = 1 - s := by linarith
          subst this
          simp only [smul_sub, sub_smul, one_smul]; abel
        rw [← this]; exact h
    have hk : (1 - s - t) ≠ 0 := by linarith
    have key : T c = (1 / (1 - s - t)) • v + (-s / (1 - s - t)) • T p + (-t / (1 - s - t)) • T q := by
      have h' : (1 - s - t) • T c + s • T p + t • T q = v := by
        rw [← h]; simp only [map_add, map_smul, map_sub]; 
        simp only [smul_sub, sub_smul, one_smul]; abel
      have e1 : T c = (1 / (1 - s - t)) • ((1 - s - t) • T c) := by
        rw [smul_smul, one_div, inv_mul_cancel₀ hk, one_smul]
      have e2 : (1 - s - t) • T c = v - s • T p - t • T q := by
        rw [← h']; abel
      rw [e1, e2]; module
    have hsum : (1 / (1 - s - t)) + (-s / (1 - s - t)) + (-t / (1 - s - t)) = 1 := by
      field_simp; ring
    have e : T c = ((-s / (1 - s - t)) • (T p - v) + (-t / (1 - s - t)) • (T q - v)) +ᵥ v := by
      rw [key, vadd_eq_add]
      have h1 : 1 / (1 - s - t) = 1 - (-s / (1 - s - t)) - (-t / (1 - s - t)) := by linarith
      rw [h1]; module
    have hv0 : v ∈ A := mem_affineSpan ℝ ⟨0, rfl⟩
    have hv1 : T p ∈ Set.range ![v, T p, T q] := ⟨1, rfl⟩
    have hv2 : T q ∈ Set.range ![v, T p, T q] := ⟨2, rfl⟩
    have hv0' : v ∈ Set.range ![v, T p, T q] := ⟨0, rfl⟩
    rw [e]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ hv0
    rw [direction_affineSpan]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hv1 hv0'))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hv2 hv0'))

/-- The linear part `E6 → ℝ³` of the three equations defining the plane of family `F` with labels `(a, b, ·)`. -/
noncomputable def engineA_planeT : Fam → ℤ → ℤ → (E6 →ₗ[ℝ] (Fin 3 → ℝ))
  | F0, _, _ => { toFun := fun z => ![z 3, z 4, z 5], map_add' := fun x y => by ext i; fin_cases i <;> simp,
                  map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  | F3, a, b => { toFun := fun z => ![z 1, z 2, z 5 - a * z 4 - b * z 3],
                  map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring,
                  map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  | F1, a, _ => { toFun := fun z => ![z 1, z 4, z 0 - a * z 2],
                  map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring,
                  map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  | F2, _, b => { toFun := fun z => ![z 2, z 3, z 0 - b * z 4],
                  map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring,
                  map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }

/-- `y` lies on the plane `(F, a, b, c)` iff `engineA_planeT F a b (toE6 y) = (a, b, c)`. -/
theorem engineA_mem_plane_iff (F : Fam) (a b c : ℤ) (y : H) :
    y ∈ plane F a b c ↔ engineA_planeT F a b (toE6 y) = ![(a : ℝ), b, c] := by
  have h0 : ∀ (u v w : ℝ) (x : Fin 3 → ℝ), (x = ![u, v, w]) ↔ (x 0 = u ∧ x 1 = v ∧ x 2 = w) := by
    intro u v w x
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2, h3⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
  have c0 : ∀ y : H, (toE6 y) 0 = y.y1 := fun _ => rfl
  have c1 : ∀ y : H, (toE6 y) 1 = y.y2 := fun _ => rfl
  have c2 : ∀ y : H, (toE6 y) 2 = y.y3 := fun _ => rfl
  have c3 : ∀ y : H, (toE6 y) 3 = y.y4 := fun _ => rfl
  have c4 : ∀ y : H, (toE6 y) 4 = y.y5 := fun _ => rfl
  have c5 : ∀ y : H, (toE6 y) 5 = y.y6 := fun _ => rfl
  cases F <;> simp only [plane, Set.mem_setOf_eq, engineA_planeT, LinearMap.coe_mk, AddHom.coe_mk, h0, c0, c1, c2, c3, c4, c5] <;>
    simp <;> (intro _ _; constructor <;> intro h <;> linarith)

/-- The linear map `engineA_planeT` is onto `ℝ³`. -/
theorem engineA_planeT_surj (F : Fam) (a b : ℤ) : Function.Surjective (engineA_planeT F a b) := by
  intro w
  cases F
  · refine ⟨WithLp.toLp 2 ![0, 0, 0, w 0, w 1, w 2], ?_⟩
    ext i; fin_cases i <;> simp [engineA_planeT]
  · refine ⟨WithLp.toLp 2 ![0, w 0, w 1, 0, 0, w 2], ?_⟩
    ext i; fin_cases i <;> simp [engineA_planeT]
  · refine ⟨WithLp.toLp 2 ![w 2, w 0, 0, 0, w 1, 0], ?_⟩
    ext i; fin_cases i <;> simp [engineA_planeT]
  · refine ⟨WithLp.toLp 2 ![w 2, 0, w 0, w 1, 0, 0], ?_⟩
    ext i; fin_cases i <;> simp [engineA_planeT]

/-- Bad apexes for one plane and one segment of `H°` lie in a proper affine subspace of `E6`. -/
theorem engineA_bad_plane (F : Fam) (a b c : ℤ) (hpar : F.par a b c) (p q : H) (hpq : SegInHcirc p q) :
    ∃ S : AffineSubspace ℝ E6, S ≠ ⊤ ∧ ∀ c' : H, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      affComb c' p q s t ∈ plane F a b c → toE6 c' ∈ S := by
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      engineA_planeT F a b (s • toE6 p + (1 - s) • toE6 q) ≠ ![(a : ℝ), b, c] := by
    intro s hs0 hs1 heq
    have h1 := hpq (1 - s) (by linarith) (by linarith)
    apply h1
    refine ⟨F, a, b, c, hpar, (engineA_mem_plane_iff F a b c _).2 ?_⟩
    rw [engineA_toE6_affComb, ← heq]
    congr 1
    module
  obtain ⟨S, hS, h⟩ := engineA_gp_bad (engineA_planeT F a b) (engineA_planeT_surj F a b)
    ![(a : ℝ), b, c] (toE6 p) (toE6 q) hseg
  refine ⟨S, hS, fun c' s t h0 h1 h2 hm => h (toE6 c') s t h0 h1 h2 ?_⟩
  rw [← engineA_toE6_affComb c' p q s t]
  exact (engineA_mem_plane_iff F a b c _).1 hm


/-- `Fam` is countable. -/
theorem engineA_gp_countableFam : Countable Fam :=
  Function.Injective.countable (f := fun F : Fam => match F with | F0 => (0 : ℕ) | F3 => 1 | F1 => 2 | F2 => 3)
    (by intro a b h; cases a <;> cases b <;> simp at h ⊢)

/-- The base point `ptO` lies in `H°` (its coordinates are not integers). -/
theorem engineA_ptO_mem : ptO ∈ Hcirc := by
  rintro ⟨F, a, b, c, hp, hm⟩
  cases F <;> simp only [plane, Set.mem_setOf_eq, ptO] at hm
  · have h := hm.1; field_simp at h; norm_cast at h; omega
  · have h := hm.1; field_simp at h; norm_cast at h; omega
  · have h := hm.1; field_simp at h; norm_cast at h; omega
  · have h := hm.1; field_simp at h; norm_cast at h; omega

/-- **Lemma (GP, general position).** For finitely many segments in `H°` and a nonempty open set `V`,
some apex `c ∈ V` has every triangle `T(c, a_m, b_m)` in `H°`.

Statement true: shrink `V` to a bounded ball; only finitely many planes meet the bounded union of the triangles
with apex in it (labels of a plane through a point are integers bounded by a polynomial in its coordinates, cf.
`planeSet_eq`, `isClosed_planeSet`). For each such plane `P` and segment `[a, b] ⊂ H°`, an apex `c` whose triangle
meets `P` at `x = c + s(a − c) + t(b − c)` has `s + t < 1` (else `x ∈ [a, b] ⊆ H°`), so
`c = (x − s a − t b)/(1 − s − t)` lies in the affine span of `P ∪ {a, b}`, a proper affine subspace
(`dim ≤ 5`). A nonempty open subset of `E6` is not covered by finitely many proper affine subspaces (each is closed
with empty interior: `AffineSubspace.interior_eq_empty`-type fact / Baire, `IsNowhereDense` finite unions).
Pass between `H` and `E6` with `toE6`, `engineA_toE6_affComb`. -/
theorem engineA_exists_apex (l : List (H × H)) (hl : ∀ e ∈ l, SegInHcirc e.1 e.2) {V : Set H}
    (hV : IsOpen V) (hne : V.Nonempty) : ∃ c ∈ V, ∀ e ∈ l, triSet c e.1 e.2 ⊆ Hcirc := by
  classical
  have := engineA_gp_countableFam
  let ι := {k : Fam × ℤ × ℤ × ℤ // k.1.par k.2.1 k.2.2.1 k.2.2.2}
  have hS : ∀ (n : Fin l.length) (k : ι), ∃ S : AffineSubspace ℝ E6, S ≠ ⊤ ∧
      ∀ c' : H, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
        affComb c' (l.get n).1 (l.get n).2 s t ∈ plane k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 → toE6 c' ∈ S :=
    fun n k => engineA_bad_plane k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2 (l.get n).1 (l.get n).2
      (hl _ (List.get_mem _ _))
  choose S hSne hSmem using hS
  have hnull : volume (⋃ (n : Fin l.length) (k : ι), (S n k : Set E6)) = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun k =>
      Measure.addHaar_affineSubspace volume _ (hSne n k)
  have hpos : 0 < volume (toE6 '' V) :=
    (isOpenEmbedding_toE6.isOpenMap V hV).measure_pos volume (hne.image _)
  obtain ⟨z, hzV, hzU⟩ : ∃ z ∈ toE6 '' V, z ∉ ⋃ (n : Fin l.length) (k : ι), (S n k : Set E6) := by
    by_contra hcon
    push Not at hcon
    have := measure_mono (μ := volume) (fun z hz => hcon z hz)
    rw [hnull] at this
    exact absurd hpos (not_lt.2 this)
  obtain ⟨c, hcV, rfl⟩ := hzV
  refine ⟨c, hcV, fun e he x hx => ?_⟩
  obtain ⟨n, rfl⟩ := List.mem_iff_get.1 he
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  intro ⟨F, a, b, c0, hp, hm⟩
  apply hzU
  simp only [Set.mem_iUnion]
  exact ⟨n, ⟨(F, a, b, c0), hp⟩, hSmem n ⟨(F, a, b, c0), hp⟩ c s t hs ht hst hm⟩


/-- **Lemma (cover).** The base point `o = ptO ∈ H°` (the base point of the relator loops `loopPts`) and countably many balls `B(b_i, r_i) ⊆ U6`, `0 < r_i ≤ 1`,
covering `U6`, whose centres are joined to `o` by segments in `H°`.

Proof plan: `o = ptO` (its coordinates `1/7, 2/11, 3/13, 5/17, …` are not integers, so it lies on no plane:
`planeSet_eq`). For `y ∈ U6` choose `ρ_y ∈ (0, 1/2]` with `B(y, 2ρ_y) ⊆ U6` (`engineA_isOpen_U6`,
`Metric.isOpen_iff`); `engineA_exists_apex [(o, o)]` with `V = toE6 ⁻¹' B(y, ρ_y)` gives `c` with
`triSet c o o ⊆ H°`, i.e. `SegInHcirc o c` (the segment `[o, c]` is `triSet c o o`, reparametrised), and then
`y ∈ B(toE6 c, ρ_y) ⊆ B(y, 2ρ_y)`. The open sets `B(toE6 c_y, ρ_y)` cover `U6`; a countable subcover exists
(`TopologicalSpace.isOpen_iUnion_countable` / `IsLindelof` of the second-countable `E6`); enumerate it by `ℕ`
(`Set.Countable.exists_eq_range`, `U6` nonempty). -/
theorem engineA_exists_cover : ∃ (b : ℕ → E6) (r : ℕ → ℝ), ptO ∈ Hcirc ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
    (∀ i, Metric.ball (b i) (r i) ⊆ engineA_U6) ∧ (∀ i, SegInHcirc ptO (toE6.symm (b i))) ∧
    ∀ y ∈ engineA_U6, ∃ i, y ∈ Metric.ball (b i) (r i) := by
  have hloc : ∀ y : E6, y ∈ engineA_U6 → ∃ (b : E6) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧
      Metric.ball b ρ ⊆ engineA_U6 ∧ SegInHcirc ptO (toE6.symm b) ∧ y ∈ Metric.ball b ρ := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 engineA_isOpen_U6 y hy
    set ρ := min (ε / 2) 1 with hρ
    have hρpos : 0 < ρ := lt_min (by linarith) one_pos
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    have hρε : ρ ≤ ε / 2 := min_le_left _ _
    obtain ⟨c, hcV, hc⟩ := engineA_exists_apex [(ptO, ptO)]
      (by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        intro t _ _
        have : affComb ptO ptO ptO t 0 = ptO := by
          apply H.ext <;> simp [affComb]
        simpa [this] using engineA_ptO_mem)
      (V := toE6 ⁻¹' Metric.ball y ρ) (Metric.isOpen_ball.preimage continuous_toE6)
      ⟨toE6.symm y, by simp [hρpos]⟩
    have hcy : toE6 c ∈ Metric.ball y ρ := hcV
    refine ⟨toE6 c, ρ, hρpos, hρ1, ?_, ?_, ?_⟩
    · intro z hz
      apply hball
      rw [Metric.mem_ball] at hz hcy ⊢
      calc dist z y ≤ dist z (toE6 c) + dist (toE6 c) y := dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add hz hcy
        _ ≤ ε := by linarith
    · intro t ht0 ht1
      have := hc (ptO, ptO) (by simp)
      have hmem : affComb ptO (toE6.symm (toE6 c)) (toE6.symm (toE6 c)) t 0 ∈ triSet c ptO ptO := by
        refine ⟨1 - t, 0, by linarith, le_rfl, by linarith, ?_⟩
        simp only [Equiv.symm_apply_apply]
        apply H.ext <;> simp [affComb] <;> ring
      exact this hmem
    · rw [Metric.mem_ball, dist_comm]; exact hcy
  choose! b ρ hρ0 hρ1 hball hseg hy using hloc
  have hU : (engineA_U6).Nonempty := ⟨toE6 ptO, by simpa [engineA_U6] using engineA_ptO_mem⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : engineA_U6 => Metric.ball (b y) (ρ y)) (fun _ => Metric.isOpen_ball)
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨y0, hy0⟩ := hU
    have : y0 ∈ ⋃ i : engineA_U6, Metric.ball (b i) (ρ i) :=
      Set.mem_iUnion.2 ⟨⟨y0, hy0⟩, hy y0 hy0⟩
    rw [← hTU, h] at this
    simp at this
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  refine ⟨fun n => b (f n), fun n => ρ (f n), engineA_ptO_mem, fun n => ⟨hρ0 _ (f n).2, hρ1 _ (f n).2⟩,
    fun n => hball _ (f n).2, fun n => hseg _ (f n).2, fun y hyU => ?_⟩
  have : y ∈ ⋃ i : engineA_U6, Metric.ball (b i) (ρ i) :=
    Set.mem_iUnion.2 ⟨⟨y, hyU⟩, hy y hyU⟩
  rw [← hTU] at this
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, hiT, hyi⟩ := this
  rw [hf] at hiT
  obtain ⟨n, rfl⟩ := hiT
  exact ⟨n, hyi⟩


end EinsteinSmallDiameter.Construction.PrequantumCert
