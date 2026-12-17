import EinsteinSmallDiameter.Construction.Complement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The smooth structure of `H ≅ ℝ⁶`, the open set `H°`, smoothness and proper discontinuity of `Π̂`

`H` (from `Nil/Group.lean`) is a structure of six real numbers. Here it receives the topology and
the (one-chart) smooth structure of `ℝ⁶ = EuclideanSpace ℝ (Fin 6)` through the coordinate
bijection `toE6`. **These instances are global**: no other file may put a different topology or
charted space on `H`.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

/-- The model space `ℝ⁶` of `H`. -/
abbrev E6 : Type := EuclideanSpace ℝ (Fin 6)

/-- The coordinate bijection `H ≃ ℝ⁶`, `y ↦ (y¹, …, y⁶)`. -/
def toE6 : H ≃ E6 where
  toFun y := WithLp.toLp 2 ![y.y1, y.y2, y.y3, y.y4, y.y5, y.y6]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv y := by rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- The topology of `H`: the one making `toE6` a homeomorphism. -/
instance : TopologicalSpace H := TopologicalSpace.induced toE6 inferInstance

instance : Nonempty H := ⟨1⟩

/-- `toE6` is an open embedding (it is a homeomorphism by construction). -/
theorem isOpenEmbedding_toE6 : IsOpenEmbedding toE6 where
  eq_induced := rfl
  injective := toE6.injective
  isOpen_range := by rw [toE6.range_eq_univ]; exact isOpen_univ

/-- `H` is charted over `ℝ⁶` by the single global chart `toE6`. -/
noncomputable instance : ChartedSpace E6 H := isOpenEmbedding_toE6.singletonChartedSpace

/-- `H` is a smooth manifold (one chart). -/
instance : IsManifold 𝓘(ℝ, E6) ∞ H := isOpenEmbedding_toE6.isManifold_singleton

/-- **Lemma (C1).** The coordinate map `toE6 : H → ℝ⁶` is smooth.

Proof plan: it is the (only) chart of `H` (`IsOpenEmbedding.singletonChartedSpace_chartAt_eq`),
and charts are smooth on their source: `contMDiffOn_chart` with source `univ`
(`contMDiffOn_univ`), or `contMDiff_iff` and `ContDiff` of the identity in charts. -/
theorem contMDiff_toE6 : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (toE6 : H → E6) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_toE6

/-- **Lemma (C1).** The inverse coordinate map `ℝ⁶ → H` is smooth.

Proof plan: `contMDiffOn_chart_symm` for the single chart (target `univ`), or `contMDiff_iff`:
read in charts it is the identity of `ℝ⁶`. -/
theorem contMDiff_toE6_symm : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (toE6.symm : E6 → H) := by
  have := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, E6)) (n := ∞) isOpenEmbedding_toE6
  rw [toE6.range_eq_univ, contMDiffOn_univ] at this
  have e : ((IsOpenEmbedding.toOpenPartialHomeomorph (⇑toE6) isOpenEmbedding_toE6).symm : E6 → H)
      = toE6.symm := by
    ext1 v
    have := isOpenEmbedding_toE6.toOpenPartialHomeomorph_left_inv (f := toE6) (x := toE6.symm v)
    simpa using this
  rw [e] at this
  exact this

/-- `toE6` is continuous. -/
lemma continuous_toE6 : Continuous (toE6 : H → E6) := continuous_induced_dom

/-- The coordinate `y1` is continuous on `H`. -/
lemma continuous_y1 : Continuous (fun y : H => y.y1) :=
  (continuous_apply (0:Fin 6)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toE6)
/-- The coordinate `y2` is continuous on `H`. -/
lemma continuous_y2 : Continuous (fun y : H => y.y2) :=
  (continuous_apply (1:Fin 6)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toE6)
/-- The coordinate `y3` is continuous on `H`. -/
lemma continuous_y3 : Continuous (fun y : H => y.y3) :=
  (continuous_apply (2:Fin 6)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toE6)
/-- The coordinate `y4` is continuous on `H`. -/
lemma continuous_y4 : Continuous (fun y : H => y.y4) :=
  (continuous_apply (3:Fin 6)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toE6)
/-- The coordinate `y5` is continuous on `H`. -/
lemma continuous_y5 : Continuous (fun y : H => y.y5) :=
  (continuous_apply (4:Fin 6)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toE6)
/-- The coordinate `y6` is continuous on `H`. -/
lemma continuous_y6 : Continuous (fun y : H => y.y6) :=
  (continuous_apply (5:Fin 6)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toE6)

/-- The even integers, as a subset of `ℝ`. -/
def evenR : Set ℝ := {x | ∃ n : ℤ, x = 2 * n}
/-- The odd integers, as a subset of `ℝ`. -/
def oddR : Set ℝ := {x | ∃ n : ℤ, x = 2 * n + 1}

/-- `evenR` is closed. -/
lemma isClosed_evenR : IsClosed evenR := by
  have : evenR = (fun x : ℝ => x / 2) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp only [evenR, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩
  rw [this]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- `oddR` is closed. -/
lemma isClosed_oddR : IsClosed oddR := by
  have : oddR = (fun x : ℝ => (x - 1) / 2) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp only [oddR, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩
  rw [this]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- The union of the planes in terms of parity conditions on the coordinates. -/
lemma planeSet_eq : planeSet =
    {y : H | y.y4 ∈ evenR ∧ y.y5 ∈ evenR ∧ y.y6 ∈ evenR} ∪
    {y : H | y.y2 ∈ oddR ∧ y.y3 ∈ oddR ∧ y.y6 - y.y2 * y.y5 - y.y3 * y.y4 ∈ oddR} ∪
    {y : H | y.y2 ∈ evenR ∧ y.y5 ∈ oddR ∧ y.y1 - y.y2 * y.y3 ∈ evenR} ∪
    {y : H | y.y3 ∈ evenR ∧ y.y4 ∈ oddR ∧ y.y1 - y.y4 * y.y5 ∈ evenR} := by
  ext y
  simp only [planeSet, Set.mem_ofPred_eq, Set.mem_union, evenR, oddR]
  constructor
  · rintro ⟨F, a, b, c, hp, hy⟩
    cases F
    · obtain ⟨pa, pb, pc⟩ := hp
      obtain ⟨h4, h5, h6⟩ := hy
      left; left; left
      refine ⟨⟨a / 2, ?_⟩, ⟨b / 2, ?_⟩, ⟨c / 2, ?_⟩⟩
      · rw [h4]; exact_mod_cast (by omega : a = 2 * (a / 2))
      · rw [h5]; exact_mod_cast (by omega : b = 2 * (b / 2))
      · rw [h6]; exact_mod_cast (by omega : c = 2 * (c / 2))
    · obtain ⟨pa, pb, pc⟩ := hp
      obtain ⟨h2, h3, h6⟩ := hy
      left; left; right
      refine ⟨⟨a / 2, ?_⟩, ⟨b / 2, ?_⟩, ⟨c / 2, ?_⟩⟩
      · rw [h2]; exact_mod_cast (by omega : a = 2 * (a / 2) + 1)
      · rw [h3]; exact_mod_cast (by omega : b = 2 * (b / 2) + 1)
      · have : y.y6 - y.y2 * y.y5 - y.y3 * y.y4 = c := by rw [h6, h2, h3]; ring
        rw [this]; exact_mod_cast (by omega : c = 2 * (c / 2) + 1)
    · obtain ⟨pa, pb, pc⟩ := hp
      obtain ⟨h2, h5, h1⟩ := hy
      left; right
      refine ⟨⟨a / 2, ?_⟩, ⟨b / 2, ?_⟩, ⟨c / 2, ?_⟩⟩
      · rw [h2]; exact_mod_cast (by omega : a = 2 * (a / 2))
      · rw [h5]; exact_mod_cast (by omega : b = 2 * (b / 2) + 1)
      · have : y.y1 - y.y2 * y.y3 = c := by rw [h1, h2]; ring
        rw [this]; exact_mod_cast (by omega : c = 2 * (c / 2))
    · obtain ⟨pa, pb, pc⟩ := hp
      obtain ⟨h3, h4, h1⟩ := hy
      right
      refine ⟨⟨a / 2, ?_⟩, ⟨b / 2, ?_⟩, ⟨c / 2, ?_⟩⟩
      · rw [h3]; exact_mod_cast (by omega : a = 2 * (a / 2))
      · rw [h4]; exact_mod_cast (by omega : b = 2 * (b / 2) + 1)
      · have : y.y1 - y.y4 * y.y5 = c := by rw [h1, h4]; ring
        rw [this]; exact_mod_cast (by omega : c = 2 * (c / 2))
  · rintro (((⟨⟨n4, h4⟩, ⟨n5, h5⟩, ⟨n6, h6⟩⟩ | ⟨⟨n2, h2⟩, ⟨n3, h3⟩, ⟨n6, h6⟩⟩) |
      ⟨⟨n2, h2⟩, ⟨n5, h5⟩, ⟨n1, h1⟩⟩) | ⟨⟨n3, h3⟩, ⟨n4, h4⟩, ⟨n1, h1⟩⟩)
    · exact ⟨Fam.F0, 2 * n4, 2 * n5, 2 * n6, ⟨by omega, by omega, by omega⟩,
        by simp [plane, h4, h5, h6]⟩
    · refine ⟨Fam.F3, 2 * n2 + 1, 2 * n3 + 1, 2 * n6 + 1, ⟨by omega, by omega, by omega⟩, ?_⟩
      simp only [plane, Set.mem_ofPred_eq]
      refine ⟨by simp [h2], by simp [h3], ?_⟩
      push_cast
      linear_combination h6 + y.y5 * h2 + y.y4 * h3
    · refine ⟨Fam.F1, 2 * n2, 2 * n5 + 1, 2 * n1, ⟨by omega, by omega, by omega⟩, ?_⟩
      simp only [plane, Set.mem_ofPred_eq]
      refine ⟨by simp [h2], by simp [h5], ?_⟩
      push_cast
      linear_combination h1 + y.y3 * h2
    · refine ⟨Fam.F2, 2 * n3, 2 * n4 + 1, 2 * n1, ⟨by omega, by omega, by omega⟩, ?_⟩
      simp only [plane, Set.mem_ofPred_eq]
      refine ⟨by simp [h3], by simp [h4], ?_⟩
      push_cast
      linear_combination h1 + y.y5 * h4

/-- **Lemma (C4).** The union of the planes is closed (`(M2)`: a locally finite
union of three-dimensional submanifolds).

Proof plan: each plane is the zero set of three polynomial (continuous) functions, hence closed.
Local finiteness: near `y₀` only finitely many labels `(a,b,c)` are possible for each family
(each label is an integer within distance `1 + |y₀|`-dependent bound of a polynomial expression
in `y`, e.g. `a = y⁴`, `b = y⁵`, `c = y⁶` for `σ`); use `LocallyFinite.isClosed_iUnion`
(index type `Fam × ℤ × ℤ × ℤ`, the sets `{y | F.par a b c ∧ y ∈ plane F a b c}`). Continuity of the
coordinates: `y ↦ y.y4 = (toE6 y) 3` is continuous (`continuous_induced_dom`). -/
theorem isClosed_planeSet : IsClosed planeSet := by
  rw [planeSet_eq]
  have e := isClosed_evenR
  have o := isClosed_oddR
  have c1 := continuous_y1; have c2 := continuous_y2; have c3 := continuous_y3
  have c4 := continuous_y4; have c5 := continuous_y5; have c6 := continuous_y6
  refine IsClosed.union (IsClosed.union (IsClosed.union ?_ ?_) ?_) ?_
  · exact (e.preimage c4).inter ((e.preimage c5).inter (e.preimage c6))
  · exact (o.preimage c2).inter ((o.preimage c3).inter (o.preimage (by fun_prop)))
  · exact (e.preimage c2).inter ((o.preimage c5).inter (e.preimage (by fun_prop)))
  · exact (e.preimage c3).inter ((o.preimage c4).inter (e.preimage (by fun_prop)))

/-- `H° = H ∖ ⋃ planes` as an open subset of the manifold `H`. -/
def HcircOpens : TopologicalSpace.Opens H := ⟨Hcirc, isClosed_planeSet.isOpen_compl⟩

/-- A self-map of `H` is smooth as soon as its six coordinates are smooth functions of the
coordinates `v : ℝ⁶`. -/
theorem contMDiff_of_coords {f : H → H}
    (h1 : ContDiff ℝ ∞ fun v : E6 => (f (toE6.symm v)).y1)
    (h2 : ContDiff ℝ ∞ fun v : E6 => (f (toE6.symm v)).y2)
    (h3 : ContDiff ℝ ∞ fun v : E6 => (f (toE6.symm v)).y3)
    (h4 : ContDiff ℝ ∞ fun v : E6 => (f (toE6.symm v)).y4)
    (h5 : ContDiff ℝ ∞ fun v : E6 => (f (toE6.symm v)).y5)
    (h6 : ContDiff ℝ ∞ fun v : E6 => (f (toE6.symm v)).y6) :
    ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ f := by
  have hG : ContDiff ℝ ∞ (fun v : E6 => toE6 (f (toE6.symm v))) := by
    rw [contDiff_piLp 2]
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (toE6 ∘ f) := by
    have e : (toE6 ∘ f) = (fun v : E6 => toE6 (f (toE6.symm v))) ∘ toE6 := by
      ext x : 1; simp
    rw [e]
    exact hG.contMDiff.comp contMDiff_toE6
  exact ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_toE6 this


/-- Coordinates of `toE6.symm`. -/
@[simp] lemma sy1 (v : E6) : (toE6.symm v).y1 = v 0 := rfl
/-- Coordinates of `toE6.symm`. -/
@[simp] lemma sy2 (v : E6) : (toE6.symm v).y2 = v 1 := rfl
/-- Coordinates of `toE6.symm`. -/
@[simp] lemma sy3 (v : E6) : (toE6.symm v).y3 = v 2 := rfl
/-- Coordinates of `toE6.symm`. -/
@[simp] lemma sy4 (v : E6) : (toE6.symm v).y4 = v 3 := rfl
/-- Coordinates of `toE6.symm`. -/
@[simp] lemma sy5 (v : E6) : (toE6.symm v).y5 = v 4 := rfl
/-- Coordinates of `toE6.symm`. -/
@[simp] lemma sy6 (v : E6) : (toE6.symm v).y6 = v 5 := rfl
/-- Coordinate functions on `ℝ⁶` are smooth (for `fun_prop`). -/
@[fun_prop] lemma contDiff_coordE6 (i : Fin 6) : ContDiff ℝ ∞ fun v : E6 => v i := by
  exact ((contDiff_piLp 2).1 contDiff_id) i


/-- **Lemma (C5).** Every element of `Π̂` is a smooth map of `H` (`Π̂` acts by
isometries of `g₀`; here only smoothness).

Proof plan: `Pihat_subset_Aset` writes `π = L γ * Q k`; in coordinates this is a polynomial map
(`Q k = L (sv k) * ofAut (gA k)`, `gA k` a sign automorphism, `L` from the group law
`H.mul_y1 … H.mul_y6`). Show `toE6 ∘ π ∘ toE6.symm` is `ContDiff` (polynomial in the coordinates:
`contDiff_pi`/`PiLp` component lemmas, `ContDiff.mul`, `contDiff_const`) and conclude with
`contMDiff_toE6`, `contMDiff_toE6_symm` and `ContDiff.contMDiff`. -/
theorem contMDiff_of_mem_Pihat {π : Equiv.Perm H} (hπ : π ∈ Pihat) :
    ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (π : H → H) := by
  obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hπ
  cases k <;> apply contMDiff_of_coords <;>
    simp [Q, sv, gA, sv1, sv2, sv3] <;> fun_prop

/-- The inverse coordinate map is continuous. -/
lemma continuous_toE6_symm : Continuous (toE6.symm : E6 → H) := contMDiff_toE6_symm.continuous

/-- The closed box `[-B,B]⁶` in `H`. -/
def box (B : ℝ) : Set H := {y | |y.y1| ≤ B ∧ |y.y2| ≤ B ∧ |y.y3| ≤ B ∧ |y.y4| ≤ B ∧ |y.y5| ≤ B ∧ |y.y6| ≤ B}

/-- The closed box is compact. -/
lemma isCompact_box (B : ℝ) : IsCompact (box B) := by
  have h : IsCompact (toE6.symm '' ((WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-B) B))) :=
    (((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)).image
      continuous_toE6_symm)
  convert h using 1
  ext y
  simp only [box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨toE6 y, ⟨![y.y1, y.y2, y.y3, y.y4, y.y5, y.y6], ?_, rfl⟩, by simp⟩
    intro i; fin_cases i <;> simpa using ‹_›
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨hw 0, hw 1, hw 2, hw 3, hw 4, hw 5⟩

/-- Shifting a real by `2n` with `n` of prescribed parity lands in `[-2,2]`. -/
lemma shift_exists (x : ℝ) (q : ℤ) : ∃ n : ℤ, n % 2 = q % 2 ∧ -2 ≤ x + 2 * n ∧ x + 2 * n ≤ 2 := by
  refine ⟨2 * (-⌊(x + 2 * q + 2) / 4⌋) + q, by omega, ?_, ?_⟩
  · have := Int.floor_le ((x + 2 * q + 2) / 4)
    push_cast; linarith
  · have := Int.lt_floor_add_one ((x + 2 * q + 2) / 4)
    push_cast; linarith

/-- `Ix` is finite (eight elements). -/
theorem finite_Ix : Finite Ix := by
  refine Finite.of_injective (fun k : Ix => (match k with
    | .i0 => (0 : Fin 8) | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4 | .i5 => 5 | .i6 => 6
    | .i7 => 7)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all <;> contradiction

open EinsteinSmallDiameter.Nil.H in
/-- The coordinates of `Q k y` are bounded by `5C+4` if those of `y` are bounded by `C`. -/
lemma Q_bound (k : Ix) (y : H) (C : ℝ) (h1 : |y.y1| ≤ C) (h2 : |y.y2| ≤ C) (h3 : |y.y3| ≤ C)
    (h4 : |y.y4| ≤ C) (h5 : |y.y5| ≤ C) (h6 : |y.y6| ≤ C) :
    |(Q k y).y1| ≤ 5 * C + 4 ∧ |(Q k y).y2| ≤ 5 * C + 4 ∧ |(Q k y).y3| ≤ 5 * C + 4 ∧
    |(Q k y).y4| ≤ 5 * C + 4 ∧ |(Q k y).y5| ≤ 5 * C + 4 ∧ |(Q k y).y6| ≤ 5 * C + 4 := by
  rw [abs_le] at h1 h2 h3 h4 h5 h6
  cases k <;> simp only [Q, sv, gA, sv1, sv2, sv3, Equiv.Perm.mul_apply, L_apply, ofAut_apply,
    H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, g1_apply, g2_apply, g3_apply, gσ_apply,
    gσ1_apply, gσ2_apply, gσ3_apply, MulEquiv.refl_apply, one_y1, one_y2, one_y3, one_y4,
    one_y5, one_y6, abs_le] <;>
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  linarith

/-- Product bound. -/
lemma abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Bound on the coordinates of `γ` from `z = γ * w`. -/
lemma gamma_bound {γ z w : H} (hz : z = γ * w) {C W : ℝ}
    (z1 : |z.y1| ≤ C) (z2 : |z.y2| ≤ C) (z3 : |z.y3| ≤ C) (z4 : |z.y4| ≤ C) (z5 : |z.y5| ≤ C)
    (z6 : |z.y6| ≤ C)
    (w1 : |w.y1| ≤ W) (w2 : |w.y2| ≤ W) (w3 : |w.y3| ≤ W) (w4 : |w.y4| ≤ W) (w5 : |w.y5| ≤ W)
    (w6 : |w.y6| ≤ W) :
    let M := C + W + 2 * ((C + W) * W)
    |γ.y1| ≤ M ∧ |γ.y2| ≤ M ∧ |γ.y3| ≤ M ∧ |γ.y4| ≤ M ∧ |γ.y5| ≤ M ∧ |γ.y6| ≤ M := by
  intro M
  have e2 : γ.y2 = z.y2 - w.y2 := by rw [hz]; simp
  have e3 : γ.y3 = z.y3 - w.y3 := by rw [hz]; simp
  have e4 : γ.y4 = z.y4 - w.y4 := by rw [hz]; simp
  have e5 : γ.y5 = z.y5 - w.y5 := by rw [hz]; simp
  have e1 : γ.y1 = z.y1 - w.y1 - γ.y2 * w.y3 - γ.y4 * w.y5 := by rw [hz]; simp; ring
  have e6 : γ.y6 = z.y6 - w.y6 - γ.y2 * w.y5 - γ.y3 * w.y4 := by rw [hz]; simp; ring
  have hW : 0 ≤ W := (abs_nonneg _).trans w1
  have hC : 0 ≤ C := (abs_nonneg _).trans z1
  have g2 : |γ.y2| ≤ C + W := by rw [e2]; exact (abs_sub _ _).trans (by linarith)
  have g3 : |γ.y3| ≤ C + W := by rw [e3]; exact (abs_sub _ _).trans (by linarith)
  have g4 : |γ.y4| ≤ C + W := by rw [e4]; exact (abs_sub _ _).trans (by linarith)
  have g5 : |γ.y5| ≤ C + W := by rw [e5]; exact (abs_sub _ _).trans (by linarith)
  have p1 := abs_mul_le' g2 w3
  have p2 := abs_mul_le' g4 w5
  have p3 := abs_mul_le' g2 w5
  have p4 := abs_mul_le' g3 w4
  have hCW : C + W ≤ M := by simp only [M]; nlinarith [mul_nonneg (add_nonneg hC hW) hW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    have := abs_sub (z.y1 - w.y1 - γ.y2 * w.y3) (γ.y4 * w.y5)
    have := abs_sub (z.y1 - w.y1) (γ.y2 * w.y3)
    have := abs_sub z.y1 w.y1
    simp only [M]; linarith
  · exact g2.trans hCW
  · exact g3.trans hCW
  · exact g4.trans hCW
  · exact g5.trans hCW
  · rw [e6]
    have := abs_sub (z.y6 - w.y6 - γ.y2 * w.y5) (γ.y3 * w.y4)
    have := abs_sub (z.y6 - w.y6) (γ.y2 * w.y5)
    have := abs_sub z.y6 w.y6
    simp only [M]; linarith

/-- A compact subset of `H` has bounded coordinates. -/
lemma bound_of_compact {K : Set H} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ y ∈ K, |y.y1| ≤ C ∧ |y.y2| ≤ C ∧ |y.y3| ≤ C ∧ |y.y4| ≤ C ∧ |y.y5| ≤ C ∧ |y.y6| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := (toE6 : H → E6)) continuous_toE6.continuousOn
  refine ⟨C, fun y hy => ?_⟩
  have h := hC y hy
  have key : ∀ i : Fin 6, |toE6 y i| ≤ C := fun i => by
    have := PiLp.norm_apply_le (toE6 y) i
    rw [Real.norm_eq_abs] at this
    linarith
  exact ⟨key 0, key 1, key 2, key 3, key 4, key 5⟩

/-- **Lemma (C5).** `Π̂` acts properly discontinuously on `H`: for a compact `K`, only
finitely many elements of `Π̂` move a point of `K` into `K`.

Proof plan: `π = L γ * Q k` with `k` among 8 indices (`Pihat_subset_Aset`, `LQ_eq_index`). If
`π y ∈ K` with `y ∈ K`, the coordinates of `γ = π(y)·(Q k y)⁻¹` are bounded by a constant
depending on `K` (polynomial group law); `γ ∈ Γ ⊂ (2ℤ)⁶` (`mem_Gamma_iff`), so finitely many `γ`.
Injectivity of `(γ, k) ↦ L γ * Q k` (`L_injective`, `LQ_eq_index`) gives finiteness. -/
theorem Pihat_properlyDiscontinuous {K : Set H} (hK : IsCompact K) :
    {π : Equiv.Perm H | π ∈ Pihat ∧ ((π : H → H) '' K ∩ K).Nonempty}.Finite := by
  have : Finite Ix := finite_Ix
  obtain ⟨C, hC⟩ := bound_of_compact hK
  set W : ℝ := 5 * C + 4
  set M : ℝ := C + W + 2 * ((C + W) * W)
  set N : ℤ := ⌈M⌉
  let f : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × Ix → Equiv.Perm H := fun t =>
    L (gam t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2.1 t.1.2.2.2.2.2) * Q t.2
  have hfin : (((Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N) ×ˢ
      (Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N)) ×ˢ (Set.univ : Set Ix)).Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
      ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))))).prod
      (Set.finite_univ (α := Ix))
  refine (hfin.image f).subset ?_
  rintro π ⟨hπ, x, ⟨y, hy, rfl⟩, hxK⟩
  obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hπ
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hC y hy
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hC _ hxK
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Q_bound k y C y1 y2 y3 y4 y5 y6
  have hz : ((L γ * Q k) y) = γ * Q k y := rfl
  rw [hz] at z1 z2 z3 z4 z5 z6
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gamma_bound (z := γ * Q k y) (γ := γ) (w := Q k y) rfl
    z1 z2 z3 z4 z5 z6 w1 w2 w3 w4 w5 w6
  obtain ⟨u, v, m, n, p, r, rfl, -, -, -⟩ := hγ
  simp only [gam] at g1 g2 g3 g4 g5 g6
  have bd : ∀ t : ℤ, |2 * (t : ℝ)| ≤ M → -N ≤ t ∧ t ≤ N := by
    intro t ht
    have hN : M ≤ N := Int.le_ceil M
    have h0 : (0:ℝ) ≤ M := (abs_nonneg _).trans ht
    rw [abs_le] at ht
    have a1 : ((-N : ℤ) : ℝ) ≤ t := by
      push_cast; nlinarith [(abs_nonneg ((t:ℝ))), (show (0:ℝ) ≤ M from h0)]
    have a2 : (t : ℝ) ≤ N := by nlinarith
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  refine ⟨((u, v, m, n, p, r), k), ⟨⟨bd _ g1, bd _ g6, bd _ g2, bd _ g4, bd _ g3, bd _ g5⟩, Set.mem_univ _⟩, rfl⟩

/-- **Lemma (C5).** `Π̂` (already `Γ`) acts cocompactly on `H`: there is a compact set
meeting every orbit (`Γ \ H` is compact).

Proof plan: `K = toE6.symm '' [-2,2]⁶` (a closed box). Given `y`, translate by `γ ∈ Γ` to bring
`y²,…,y⁵` into `[-2,2]` (`gam` with suitable even entries, `gam_mem`), then translate by a central
element `(2u,0,0,0,0,2v)` with `u ≡ v (mod 2)` to bring `y¹, y⁶` into `[-2,2]` (the central
elements act by translation in `y¹, y⁶` only, `H.mul_y1`, `H.mul_y6`). `L γ ∈ GammaP ≤ Pihat`
(`L_mem_GammaP`, `GammaP_le_Pihat`). -/
theorem exists_compact_fundamental :
    ∃ K : Set H, IsCompact K ∧ ∀ y : H, ∃ π ∈ Pihat, (π : H → H) y ∈ K := by
  refine ⟨box 2, isCompact_box 2, fun y => ?_⟩
  obtain ⟨m, hm, hm1, hm2⟩ := shift_exists y.y2 0
  obtain ⟨n, hn, hn1, hn2⟩ := shift_exists y.y4 m
  obtain ⟨p, hp, hp1, hp2⟩ := shift_exists y.y3 0
  obtain ⟨r, hr, hr1, hr2⟩ := shift_exists y.y5 p
  obtain ⟨u, hu, hu1, hu2⟩ := shift_exists (y.y1 + 2 * m * y.y3 + 2 * n * y.y5) 0
  obtain ⟨v, hv, hv1, hv2⟩ := shift_exists (y.y6 + 2 * m * y.y5 + 2 * p * y.y4) u
  have hγ : gam u v m n p r ∈ Gamma := gam_mem (by omega) (by omega) (by omega)
  refine ⟨L (gam u v m n p r), GammaP_le_Pihat (L_mem_GammaP hγ), ?_⟩
  simp only [L_apply, box, Set.mem_ofPred_eq, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
    H.mul_y6, gam, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

/-- The action of `Π̂` on `H°`, as a homomorphism to the permutations of `H°` (`Π̂` acts on
`B`, `B/σ = Π̂ \ H°`). -/
def actPihat : Pihat →* Equiv.Perm HcircOpens where
  toFun π := (π.1 : Equiv.Perm H).subtypeEquiv (fun y => Pihat_mem_Hcirc_iff π.2 y)
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

@[simp] theorem actPihat_apply_coe (π : Pihat) (y : HcircOpens) :
    ((actPihat π y : HcircOpens) : H) = (π.1 : H → H) y := rfl

end EinsteinSmallDiameter.Construction
