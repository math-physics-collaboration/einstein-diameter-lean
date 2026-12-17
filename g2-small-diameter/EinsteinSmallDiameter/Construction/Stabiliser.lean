import EinsteinSmallDiameter.Construction.HSmooth
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# The stabiliser of the plane `N_σ` and its action in the product chart

The elements of the
stabiliser `Π_P` act on the tangent and on the transverse frame of `P` by diagonal sign matrices of
determinant one.

The core of `M` (all four of them) is `Π_σ \ (N × Y_{<r₁})` with
`Π_σ = Stab_Π(N_σ)` acting on `N ≅ ℝ³` through `n ↦ coreN π n` (an affine map of the Heisenberg
group) and on `Y` through the rotation `rho π ∈ D₂ ⊂ SO(3)`.

Convention for `rho`: the axes of `Y` are `x = (X⁶, X⁴, −X⁵)`, so a
sign change `(s₄, s₅, s₆)` of `(X⁴, X⁵, X⁶)` acts on `Y` by `diag(s₆, s₄, s₅)`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil
open scoped Pointwise
open EinsteinSmallDiameter.Nil.H

/-- `ℝ³`, the model of the Heisenberg group `N_σ` and of the transverse space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `Π_σ`: the stabiliser in `Π` of the plane `N_σ = plane F0 0 0 0` (`Π_P` for `P = N_σ`). -/
def coreGroup : Subgroup (Equiv.Perm H) := planeStab Fam.F0 0 0 0

/-- The point `n ∈ N_σ` with coordinates `(n¹, n², n³)`. -/
def nPoint (n : E3) : H := prodChart (n 0) (n 1) (n 2) 0 0 0

/-- The action of `π ∈ Π_σ` on `N_σ ≅ ℝ³`: `n ↦ π(n)` read in the coordinates `(y¹, y², y³)`. -/
def coreN (π : Equiv.Perm H) (n : E3) : E3 :=
  WithLp.toLp 2 ![(π (nPoint n)).y1, (π (nPoint n)).y2, (π (nPoint n)).y3]

/-- The sign of `π` on the transverse coordinate `x⁴`. -/
def s4 (π : Equiv.Perm H) : ℝ := (π ⟨0, 0, 0, 1, 0, 0⟩).y4 - (π 1).y4
/-- The sign of `π` on the transverse coordinate `x⁵`. -/
def s5 (π : Equiv.Perm H) : ℝ := (π ⟨0, 0, 0, 0, 1, 0⟩).y5 - (π 1).y5
/-- The sign of `π` on the transverse coordinate `x⁶`. -/
def s6 (π : Equiv.Perm H) : ℝ := (π ⟨0, 0, 0, 0, 0, 1⟩).y6 - (π 1).y6

/-- The rotation of `Y` induced by `π ∈ Π_σ`: `diag(s₆, s₄, s₅)` (axes `x = (X⁶, X⁴, −X⁵)`). -/
def rhoMat (π : Equiv.Perm H) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s6 π, s4 π, s5 π]

/-- Every element of `Π` is `y ↦ δ · g(y)` with `g` one of the four sign automorphisms
`id, g₁, g₂, g₃` (written as a `signMap` with entries satisfying the criterion of `signMap_mul_iff`);
the signs on the coordinates `4,5,6` are `(+,+,+), (−,+,−), (+,−,−), (−,−,+)`. -/
lemma Pi_form {π : Equiv.Perm H} (hπ : π ∈ Pi) :
    ∃ (δ : H) (s1 s2 s3 s4 s5 s6 : ℝ),
      ((s1 = s2 * s3 ∧ s1 = s4 * s5) ∧ (s6 = s2 * s5 ∧ s6 = s3 * s4)) ∧
      ((s4 = 1 ∧ s5 = 1 ∧ s6 = 1) ∨ (s4 = -1 ∧ s5 = 1 ∧ s6 = -1) ∨
        (s4 = 1 ∧ s5 = -1 ∧ s6 = -1) ∨ (s4 = -1 ∧ s5 = -1 ∧ s6 = 1)) ∧
      ∀ y, π y = δ * signMap s1 s2 s3 s4 s5 s6 y := by
  obtain ⟨γ, _, k, hk, rfl⟩ := Pi_subset_AsetPi hπ
  cases k <;> simp only [Ix.low] at hk <;> try exact absurd hk (by decide)
  · refine ⟨γ, 1,1,1,1,1,1, by norm_num, by norm_num, fun y => ?_⟩
    ext <;> simp [Q, sv, gA, ofAut]
  · refine ⟨γ * sv1, -1,-1,1,-1,1,-1, by norm_num, by norm_num, fun y => ?_⟩
    ext <;> simp [Q, sv, gA, ofAut] <;> ring
  · refine ⟨γ * sv2, -1,1,-1,1,-1,-1, by norm_num, by norm_num, fun y => ?_⟩
    ext <;> simp [Q, sv, gA, ofAut] <;> ring
  · refine ⟨γ * sv3, 1,-1,-1,-1,-1,1, by norm_num, by norm_num, fun y => ?_⟩
    ext <;> simp [Q, sv, gA, ofAut] <;> ring


/-- An element of `Π_σ` maps `N_σ` into itself. -/
lemma stab_mem_plane {π : Equiv.Perm H} (hπ : π ∈ coreGroup) {y : H} (hy : y ∈ plane Fam.F0 0 0 0) :
    π y ∈ plane Fam.F0 0 0 0 := by
  have h : π • plane Fam.F0 0 0 0 = plane Fam.F0 0 0 0 := hπ.2
  rw [← h]
  exact Set.smul_mem_smul_set hy

/-- **Lemma (C8).** **The stabiliser in the product chart**:
`π ∈ Π_σ` maps `n·(0,0,0,x)` to `π(n)·(0,0,0,s₄x⁴, s₅x⁵, s₆x⁶)`.

Proof plan: `π = L δ * Q k = L δ' ∘ g` with `g = gA k` a sign automorphism (`Pihat_subset_Aset`,
`Q`, `sv`, `gA`); `g(n·s(x)) = g(n)·s(g x)` since `g` is an automorphism and `g(0,0,0,x)` only changes
signs (`gσ_apply`, `g1_apply`, …); `π(N_σ) = N_σ` forces `δ' ∈ N_σ`, so `δ' g(n) ∈ N_σ`. The signs
are read off as `s₄ π = g₄` etc. (unfold `s4`). Then `prodChart_eq_mul` and `ext` with
`H.mul_y*`, `ring`. -/
theorem stab_prodChart {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (n : E3) (x4 x5 x6 : ℝ) :
    π (prodChart (n 0) (n 1) (n 2) x4 x5 x6) =
      prodChart (coreN π n 0) (coreN π n 1) (coreN π n 2) (s4 π * x4) (s5 π * x5) (s6 π * x6) := by
  obtain ⟨δ, t1, t2, t3, t4, t5, t6, hc, hs, hf⟩ := Pi_form hπ.1
  have hmem := stab_mem_plane hπ (y := nPoint n) (by simp [nPoint, prodChart, plane])
  simp only [plane, Set.mem_ofPred_eq, Int.cast_zero] at hmem
  rw [hf] at hmem
  have e4 : s4 π = t4 := by
    have := hf ⟨0, 0, 0, 1, 0, 0⟩
    have h1 := hf 1
    simp only [s4, this, h1]; simp
  have e5 : s5 π = t5 := by
    have := hf ⟨0, 0, 0, 0, 1, 0⟩
    have h1 := hf 1
    simp only [s5, this, h1]; simp
  have e6 : s6 π = t6 := by
    have := hf ⟨0, 0, 0, 0, 0, 1⟩
    have h1 := hf 1
    simp only [s6, this, h1]; simp
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  simp [nPoint, prodChart, signMap] at hmem
  obtain ⟨m4, m5, m6⟩ := hmem
  rw [hf]
  ext <;> simp [coreN, nPoint, prodChart, signMap, e4, e5, e6, hf, m4, m5, m6]
  linear_combination (n 1 * x5) * c3 + (n 2 * x4) * c4


/-- The signs `(s₄, s₅, s₆)` of an element of `Π` are one of `(+,+,+), (−,+,−), (+,−,−), (−,−,+)`. -/
lemma Pi_signs {π : Equiv.Perm H} (hπ : π ∈ Pi) :
    (s4 π = 1 ∧ s5 π = 1 ∧ s6 π = 1) ∨ (s4 π = -1 ∧ s5 π = 1 ∧ s6 π = -1) ∨
      (s4 π = 1 ∧ s5 π = -1 ∧ s6 π = -1) ∨ (s4 π = -1 ∧ s5 π = -1 ∧ s6 π = 1) := by
  obtain ⟨δ, t1, t2, t3, t4, t5, t6, hc, hs, hf⟩ := Pi_form hπ
  have e4 : s4 π = t4 := by
    simp only [s4, hf]; simp
  have e5 : s5 π = t5 := by
    simp only [s5, hf]; simp
  have e6 : s6 π = t6 := by
    simp only [s6, hf]; simp
  rw [e4, e5, e6]; exact hs

/-- `stab_prodChart` for an arbitrary point `y` of `H`. -/
lemma stab_apply {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (y : H) :
    π y = prodChart (coreN π (WithLp.toLp 2 ![y.y1, y.y2, y.y3]) 0)
      (coreN π (WithLp.toLp 2 ![y.y1, y.y2, y.y3]) 1)
      (coreN π (WithLp.toLp 2 ![y.y1, y.y2, y.y3]) 2)
      (s4 π * y.y4) (s5 π * y.y5) (s6 π * (y.y6 - y.y2 * y.y5 - y.y3 * y.y4)) := by
  have h := stab_prodChart hπ (WithLp.toLp 2 ![y.y1, y.y2, y.y3]) y.y4 y.y5
    (y.y6 - y.y2 * y.y5 - y.y3 * y.y4)
  have e : prodChart ((WithLp.toLp 2 ![y.y1, y.y2, y.y3] : E3) 0) ((WithLp.toLp 2 ![y.y1, y.y2, y.y3] : E3) 1)
      ((WithLp.toLp 2 ![y.y1, y.y2, y.y3] : E3) 2) y.y4 y.y5 (y.y6 - y.y2 * y.y5 - y.y3 * y.y4) = y := by
    ext <;> simp [prodChart] <;> ring
  rw [e] at h
  exact h

/-- The `y⁴`-coordinate of `π y` is `s₄ y⁴`. -/
lemma stab_y4 {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (y : H) : (π y).y4 = s4 π * y.y4 := by
  rw [stab_apply hπ]; simp [prodChart]

/-- The `y⁵`-coordinate of `π y` is `s₅ y⁵`. -/
lemma stab_y5 {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (y : H) : (π y).y5 = s5 π * y.y5 := by
  rw [stab_apply hπ]; simp [prodChart]

/-- The `y⁶`-coordinate of `π y` is `s₆ y⁶` when `y⁴ = y⁵ = 0`. -/
lemma stab_y6 {π : Equiv.Perm H} (hπ : π ∈ coreGroup) {y : H} (h4 : y.y4 = 0) (h5 : y.y5 = 0) :
    (π y).y6 = s6 π * y.y6 := by
  rw [stab_apply hπ]; simp [prodChart, h4, h5]

/-- `π (n) = π(n)` as a point of `N_σ`: `π` maps `nPoint n` to `nPoint (coreN π n)`. -/
lemma nPoint_apply {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (n : E3) :
    π (nPoint n) = nPoint (coreN π n) := by
  have h := stab_prodChart hπ n 0 0 0
  simp only [mul_zero] at h
  exact h

/-- **Lemma (C8).** The signs of an element of `Π_σ` are `±1` with product `1` (diagonal
sign matrices of determinant one); hence `rhoMat π ∈ SO(3)`.

Proof plan: the eight linear parts `gA k`; `π ∈ Π` forces `k` low (`Pi_subset_AsetPi`), and for
`g₁, g₂, g₃, id` the signs on `(4,5,6)` are `(−,+,−), (+,−,−), (−,−,+), (+,+,+)`. Membership in
`Matrix.specialOrthogonalGroup`: `Matrix.mem_specialOrthogonalGroup_iff`, orthogonality of a
diagonal `±1` matrix (`Matrix.diagonal_mul_diagonal`, `Matrix.diagonal_transpose`) and
`Matrix.det_diagonal`, `Fin.prod_univ_three`. -/
theorem rhoMat_mem {π : Equiv.Perm H} (hπ : π ∈ coreGroup) :
    rhoMat π ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff]
  unfold rhoMat
  rcases Pi_signs hπ.1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rw [a, b, c] <;>
    refine ⟨?_, ?_⟩ <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.det_diagonal, Fin.prod_univ_three]  <;> (funext i; fin_cases i <;> simp)

/-- **Lemma (C8).** `rho` is multiplicative on `Π_σ`.

Proof plan: from `stab_prodChart` applied to `π * π'` and to `π`, `π'` at `n = 0`, `x = e₄, e₅, e₆`
the signs multiply: `s4 (π * π') = s4 π * s4 π'` etc. (compare `linSign_mul` in `Nil/Lattice.lean`);
then `Matrix.diagonal_mul_diagonal`. -/
theorem rhoMat_mul {π π' : Equiv.Perm H} (hπ : π ∈ coreGroup) (hπ' : π' ∈ coreGroup) :
    rhoMat (π * π') = rhoMat π * rhoMat π' := by
  have h4 : s4 (π * π') = s4 π * s4 π' := by
    have A := stab_y4 hπ (π' ⟨0, 0, 0, 1, 0, 0⟩)
    have B := stab_y4 hπ (π' 1)
    have e : s4 π' = (π' ⟨0, 0, 0, 1, 0, 0⟩).y4 - (π' 1).y4 := rfl
    show (π (π' ⟨0, 0, 0, 1, 0, 0⟩)).y4 - (π (π' 1)).y4 = _
    rw [A, B, e]; ring
  have h5 : s5 (π * π') = s5 π * s5 π' := by
    have A := stab_y5 hπ (π' ⟨0, 0, 0, 0, 1, 0⟩)
    have B := stab_y5 hπ (π' 1)
    have e : s5 π' = (π' ⟨0, 0, 0, 0, 1, 0⟩).y5 - (π' 1).y5 := rfl
    show (π (π' ⟨0, 0, 0, 0, 1, 0⟩)).y5 - (π (π' 1)).y5 = _
    rw [A, B, e]; ring
  have h6 : s6 (π * π') = s6 π * s6 π' := by
    have A := stab_y6 hπ (y := π' ⟨0, 0, 0, 0, 0, 1⟩) (by rw [stab_y4 hπ']; simp) (by rw [stab_y5 hπ']; simp)
    have B := stab_y6 hπ (y := π' 1) (by rw [stab_y4 hπ']; simp) (by rw [stab_y5 hπ']; simp)
    have e : s6 π' = (π' ⟨0, 0, 0, 0, 0, 1⟩).y6 - (π' 1).y6 := rfl
    show (π (π' ⟨0, 0, 0, 0, 0, 1⟩)).y6 - (π (π' 1)).y6 = _
    rw [A, B, e]; ring
  simp only [rhoMat, h4, h5, h6, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i; fin_cases i <;> simp

/-- **Lemma (C8).** `rho 1 = 1`.

Proof plan: unfold `s4 s5 s6` at `π = 1` (`Equiv.Perm.coe_one`, `H.one_y*`), then
`Matrix.diagonal_one` after `ext i; fin_cases i`. -/
theorem rhoMat_one : rhoMat 1 = 1 := by
  simp [rhoMat, s4, s5, s6]
  funext i; fin_cases i <;> simp

/-- The homomorphism `Π_σ → D₂ ⊂ SO(3)` by which `Π_σ` acts on the Atiyah–Hitchin manifold
(the homomorphism `Π_P → D₂ ⊂ SO(3)` given by its action on the
transverse frame). -/
def rho : coreGroup →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun π := ⟨rhoMat π.1, rhoMat_mem π.2⟩
  map_one' := Subtype.ext rhoMat_one
  map_mul' a b := Subtype.ext (rhoMat_mul a.2 b.2)

/-- **Lemma (C8).** `coreN` is an action: `coreN (π π') = coreN π ∘ coreN π'` on `Π_σ`, and
`coreN 1 = id`.

Proof plan: `stab_prodChart` with `x = 0` shows `π (nPoint n) = nPoint (coreN π n)`; then
`Equiv.Perm.mul_apply`. For `1`: `simp [coreN, nPoint, prodChart]` and `PiLp`/`WithLp` ext. -/
theorem coreN_mul {π π' : Equiv.Perm H} (hπ : π ∈ coreGroup) (hπ' : π' ∈ coreGroup) (n : E3) :
    coreN (π * π') n = coreN π (coreN π' n) ∧ coreN 1 n = n := by
  have key : π (π' (nPoint n)) = π (nPoint (coreN π' n)) := by
    rw [nPoint_apply hπ']
  constructor
  · ext i
    fin_cases i
    · exact congrArg H.y1 key
    · exact congrArg H.y2 key
    · exact congrArg H.y3 key
  · ext i
    fin_cases i <;> rfl

/-- **Lemma (C8).** `Π_σ` acts freely on `N_σ` (free-action lemma).

Proof plan: `stab_prodChart` with `x = 0` gives `π (nPoint n) = nPoint (coreN π n) = nPoint n`;
`lem_free` (`Nil/Free.lean`) with `coreGroup ≤ Pi` (`inf_le_left`). -/
theorem coreGroup_free {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (n : E3) (h : coreN π n = n) :
    π = 1 := by
  refine lem_free hπ.1 (nPoint n) ?_
  rw [nPoint_apply hπ, h]

/-- `n ↦ nPoint n` is continuous `ℝ³ → H`. -/
lemma nPoint_continuous : Continuous nPoint := by
  rw [continuous_induced_rng]
  have : (toE6 ∘ nPoint) = fun n : E3 => (WithLp.toLp 2 ![n 0, n 1, n 2, 0, 0, 0] : E6) := by
    funext n; ext i; fin_cases i <;> simp [nPoint, prodChart] <;> rfl
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 0)
  · exact (PiLp.continuous_apply 2 _ 1)
  · exact (PiLp.continuous_apply 2 _ 2)
  all_goals exact continuous_const

/-- **Lemma (C8).** `Π_σ` acts properly discontinuously on `N_σ ≅ ℝ³`.

Proof plan: `nPoint` is continuous; `nPoint '' K` is compact; if `coreN π n ∈ K` for some `n ∈ K`
then `π '' (nPoint '' K)` meets `nPoint '' K` (`stab_prodChart` with `x = 0`); apply
`Pihat_properlyDiscontinuous` and `coreGroup ≤ Pi ≤ Pihat`. -/
theorem coreGroup_properlyDiscontinuous {K : Set E3} (hK : IsCompact K) :
    {π : Equiv.Perm H | π ∈ coreGroup ∧ (coreN π '' K ∩ K).Nonempty}.Finite := by
  refine (Pihat_properlyDiscontinuous (hK.image nPoint_continuous)).subset ?_
  rintro π ⟨hπ, n, ⟨m, hm, rfl⟩, hn⟩
  refine ⟨Pi_le_Pihat hπ.1, nPoint (coreN π m), ⟨nPoint m, ⟨m, hm, rfl⟩, nPoint_apply hπ m⟩,
    ⟨coreN π m, hn, rfl⟩⟩

/-- Shift a real number into `[0,4)` by a multiple of `4`. -/
lemma exists_shift4 (t : ℝ) : ∃ z : ℤ, 0 ≤ t + 4 * z ∧ t + 4 * z < 4 := by
  refine ⟨-⌊t / 4⌋, ?_, ?_⟩
  · have := Int.floor_le (t / 4)
    push_cast; linarith
  · have := Int.lt_floor_add_one (t / 4)
    push_cast; linarith

/-- Left translation by an element of `Γ` with `γ⁴ = γ⁵ = γ⁶ = 0` lies in `Π_σ`. -/
lemma L_mem_coreGroup {γ : H} (hγ : γ ∈ Gamma) (h4 : γ.y4 = 0) (h5 : γ.y5 = 0) (h6 : γ.y6 = 0) :
    L γ ∈ coreGroup := by
  refine ⟨GammaP_le_Pi (L_mem_GammaP hγ), ?_⟩
  change L γ ∈ MulAction.stabilizer (Equiv.Perm H) (plane Fam.F0 0 0 0)
  rw [MulAction.mem_stabilizer_iff]
  ext y
  simp only [Set.mem_smul_set, Equiv.Perm.smul_def, plane, Set.mem_ofPred_eq, Int.cast_zero, L_apply]
  constructor
  · rintro ⟨x, ⟨a, b, c⟩, rfl⟩
    simp [h4, h5, h6, a, b, c]
  · rintro ⟨a, b, c⟩
    refine ⟨γ⁻¹ * y, ?_, by simp⟩
    simp [h4, h5, h6, a, b, c]

/-- **Lemma (C8).** `Π_σ` acts cocompactly on `N_σ` (`Σ_F = Π_P \ P` is compact).

Proof plan (`v = 0`, since `y⁶` shifts by `γ⁶`): the elements `L γ` with `γ = (4z, 4a, 4b, 0, 0, 0)` lie in `Γ`
(`gam_mem`) and preserve `N_σ` (`H.mul_y4,5,6`), hence lie in `Π_σ`; they translate `(n², n³)`
by `4ℤ²` and then `n¹` by `2ℤ` (`H.mul_y1`). Take `K` = the closed box `[-4,4]³`
(`Metric.isCompact_iff_isClosed_bounded`, or `isCompact_univ_pi` via `PiLp` homeomorphism). -/
theorem coreGroup_cocompact :
    ∃ K : Set E3, IsCompact K ∧ ∀ n : E3, ∃ π ∈ coreGroup, coreN π n ∈ K := by
  refine ⟨Metric.closedBall 0 7, isCompact_closedBall _ _, fun n => ?_⟩
  obtain ⟨a, ha0, ha1⟩ := exists_shift4 (n 1)
  obtain ⟨b, hb0, hb1⟩ := exists_shift4 (n 2)
  obtain ⟨z, hz0, hz1⟩ := exists_shift4 (n 0 + 4 * a * n 2)
  have hγ : gam (2 * z) 0 (2 * a) 0 (2 * b) 0 ∈ Gamma :=
    gam_mem (by omega) (by omega) (by omega)
  refine ⟨L (gam (2 * z) 0 (2 * a) 0 (2 * b) 0), L_mem_coreGroup hγ (by simp [gam]) (by simp [gam])
    (by simp [gam]), ?_⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp [Fin.sum_univ_three, coreN, nPoint, prodChart, gam]
  have e1 : 2 * (2 * (z : ℝ)) + n 0 + 2 * (2 * (a : ℝ)) * n 2 = n 0 + 4 * a * n 2 + 4 * z := by ring
  have e2 : 2 * (2 * (a : ℝ)) + n 1 = n 1 + 4 * a := by ring
  have e3 : 2 * (2 * (b : ℝ)) + n 2 = n 2 + 4 * b := by ring
  rw [e1, e2, e3]
  nlinarith

end EinsteinSmallDiameter.Construction
