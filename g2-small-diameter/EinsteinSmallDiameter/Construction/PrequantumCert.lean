import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# The integer certificate of the bulk circle bundle

All data below were produced by exact
computation; nothing here depends on GAP/HAP.

* `relWord j` (`j < 30`): the relators of the presentation `Π = ⟨t₁,t₂,a,b,c,d,z,w | R₀,…,R₂₉⟩`, as lists of
  (generator index, exponent ±1); generators in the order `t₁ = θ₁, t₂ = θ₂, a, b, c, d, z, w`
  (`PrequantumGroup.piGen`).
* `CK` (20×30): augmentation rows of the 20 identities among relations (closed PL 2-cycles `S_k`,
  `PrequantumPL.identData`).
* `Eexp` (30×8): exponent sums of the relators (rescaling the lift of generator `i` by `e^{2πitᵢ}`
  changes the value of relator `j` by `e^{2πi (Eexp t)_j}`).
* `L24 j = ∫_{D_j} dy²∧dy⁴`, `L35 j = ∫_{D_j} dy³∧dy⁵` on the relator discs (exact rationals).
* `ucert r`: integer vectors with `CK u_r = 2 e_r` (`r ≠ detIdx`), `CK u_det = 4 e_det`.
* `wa = Eexp ta + L24/4`, `wb = Eexp tb + L35/4`: integer kernel vectors (shift `(a, b)` by `1/4`).

The theorem `algebraic_core` is the algebraic heart of the route.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open Matrix

/-- The 30 relators, as words `[(generator, ±1), …]` read from left to right. -/
def relWord : Fin 30 → List (Fin 8 × ℤ) :=
  ![[(0, 1), (0, 1), (5, -1), (4, -1)],
    [(1, 1), (1, 1), (3, -1), (2, -1)],
    [(1, 1), (0, 1), (7, -1), (6, -1), (5, -1), (4, -1), (3, 1), (2, 1), (1, -1), (0, -1)],
    [(2, 1), (0, 1), (7, 1), (7, 1), (2, 1), (0, -1)],
    [(3, 1), (0, 1), (6, 1), (6, 1), (3, 1), (0, -1)],
    [(4, 1), (0, 1), (4, -1), (0, -1)],
    [(5, 1), (0, 1), (5, -1), (0, -1)],
    [(0, 1), (6, -1), (0, -1), (6, -1)],
    [(0, 1), (7, -1), (0, -1), (7, -1)],
    [(2, 1), (1, 1), (2, -1), (1, -1)],
    [(3, 1), (1, 1), (3, -1), (1, -1)],
    [(4, 1), (1, 1), (6, -1), (6, -1), (4, 1), (1, -1)],
    [(5, 1), (1, 1), (7, -1), (7, -1), (5, 1), (1, -1)],
    [(1, 1), (6, -1), (1, -1), (6, -1)],
    [(1, 1), (7, -1), (1, -1), (7, -1)],
    [(2, 1), (3, 1), (2, -1), (3, -1)],
    [(2, 1), (4, 1), (6, -1), (6, -1), (7, -1), (7, -1), (2, -1), (4, -1)],
    [(2, 1), (5, 1), (6, 1), (6, 1), (7, -1), (7, -1), (2, -1), (5, -1)],
    [(3, 1), (4, 1), (6, -1), (6, -1), (7, 1), (7, 1), (3, -1), (4, -1)],
    [(3, 1), (5, 1), (6, -1), (6, -1), (7, -1), (7, -1), (3, -1), (5, -1)],
    [(4, 1), (5, 1), (4, -1), (5, -1)],
    [(2, 1), (6, 1), (2, -1), (6, -1)],
    [(2, 1), (7, 1), (2, -1), (7, -1)],
    [(3, 1), (6, 1), (3, -1), (6, -1)],
    [(3, 1), (7, 1), (3, -1), (7, -1)],
    [(4, 1), (6, 1), (4, -1), (6, -1)],
    [(4, 1), (7, 1), (4, -1), (7, -1)],
    [(5, 1), (6, 1), (5, -1), (6, -1)],
    [(5, 1), (7, 1), (5, -1), (7, -1)],
    [(6, 1), (7, 1), (6, -1), (7, -1)]]

/-- Augmentation rows of the 20 identities (rows `K` of the HAP 3-cells; they are closed
PL 2-cycles). Row `14` is the detector (HAP row 28). -/
def CK : Matrix (Fin 20) (Fin 30) ℤ :=
  !![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 1, 1, 0, 0, 0, 0, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 3, 3, 1, 1, -3, -1, 1, -5;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, -2, 0, 0, 0, 2, -2, 4;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 1, 0, 0, 0, 0, -2, -2, 2, 0, 0, 0, -4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 1, 0, 0, 0, 2, -2, 0, 0, 0, 2, -4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2, 0, 0, 2, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]

/-- Exponent sums `Eexp j i` of generator `i` in relator `j`. -/
def Eexp : Matrix (Fin 30) (Fin 8) ℤ :=
  !![2, 0, 0, 0, -1, -1, 0, 0;
    0, 2, -1, -1, 0, 0, 0, 0;
    0, 0, 1, 1, -1, -1, -1, -1;
    0, 0, 2, 0, 0, 0, 0, 2;
    0, 0, 0, 2, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 0, -2, 0;
    0, 0, 0, 0, 0, 2, 0, -2;
    0, 0, 0, 0, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -2, -2;
    0, 0, 0, 0, 0, 0, 2, -2;
    0, 0, 0, 0, 0, 0, -2, 2;
    0, 0, 0, 0, 0, 0, -2, -2;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0]

/-- `L24 j = ∫_{D_j} dy² ∧ dy⁴` over the relator disc `D_j` (cone from `c₂` over the loop of `R_j`
through `o`), exact. -/
def L24 : Fin 30 → ℚ :=
  ![0, 4, (48/17), (-84/187), (-356/187), 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `L35 j = ∫_{D_j} dy³ ∧ dy⁵`, exact. -/
def L35 : Fin 30 → ℚ :=
  ![4, 0, (104/19), 0, 0, -4, 4, 0, 0, 0, 0, (-136/247), (-592/247), 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The certificate vectors `u_r`. -/
def ucert : Fin 20 → Fin 30 → ℤ :=
  ![![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
    ![0, 0, 0, -6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, -1, -1, 1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 6, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -3, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, -3, 9, 9, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 3, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -2, -2, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, -1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0]]

/-- Integer kernel vector realising the shift `a ↦ a + 1/4`. -/
def wa : Fin 30 → ℤ := ![-2, -2, -2, 4, -2, 0, 0, -2, -2, -1, 1, -2, -2, -2, -2, -2, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Integer kernel vector realising the shift `b ↦ b + 1/4`. -/
def wb : Fin 30 → ℤ := ![-2, -2, -2, 4, -2, -1, 1, -2, -2, 0, 0, -2, -2, -2, -2, 0, -4, 0, 0, -4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- `wa = Eexp ta + L24/4`. -/
def ta : Fin 8 → ℚ := ![-1, (-63/34), (395/374), (-659/374), 0, 0, 1, 1]
/-- `wb = Eexp tb + L35/4`. -/
def tb : Fin 8 → ℚ := ![(-25/19), (-3/2), 1, -2, (17/247), (74/247), 1, 1]

/-- The detector row (identity `S₂₈`, consistency of the triple `(t₁, a, z)`). -/
def detIdx : Fin 20 := 14

/-- Real versions of the data. -/
noncomputable def CKr : Matrix (Fin 20) (Fin 30) ℝ := CK.map (Int.cast : ℤ → ℝ)
/-- `Eexp` over `ℝ`. -/
noncomputable def Er : Matrix (Fin 30) (Fin 8) ℝ := Eexp.map (Int.cast : ℤ → ℝ)
/-- `L24` over `ℝ`. -/
noncomputable def L24r : Fin 30 → ℝ := fun j => (L24 j : ℝ)
/-- `L35` over `ℝ`. -/
noncomputable def L35r : Fin 30 → ℝ := fun j => (L35 j : ℝ)

/-- `CK_mulVec_ucert` for `r = 0` (computation). -/
theorem CK_mulVec_ucert_0 : CK *ᵥ ucert ⟨0, by decide⟩ =
    fun k => if k = ⟨0, by decide⟩ then (if (⟨0, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 1` (computation). -/
theorem CK_mulVec_ucert_1 : CK *ᵥ ucert ⟨1, by decide⟩ =
    fun k => if k = ⟨1, by decide⟩ then (if (⟨1, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 2` (computation). -/
theorem CK_mulVec_ucert_2 : CK *ᵥ ucert ⟨2, by decide⟩ =
    fun k => if k = ⟨2, by decide⟩ then (if (⟨2, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 3` (computation). -/
theorem CK_mulVec_ucert_3 : CK *ᵥ ucert ⟨3, by decide⟩ =
    fun k => if k = ⟨3, by decide⟩ then (if (⟨3, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 4` (computation). -/
theorem CK_mulVec_ucert_4 : CK *ᵥ ucert ⟨4, by decide⟩ =
    fun k => if k = ⟨4, by decide⟩ then (if (⟨4, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 5` (computation). -/
theorem CK_mulVec_ucert_5 : CK *ᵥ ucert ⟨5, by decide⟩ =
    fun k => if k = ⟨5, by decide⟩ then (if (⟨5, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 6` (computation). -/
theorem CK_mulVec_ucert_6 : CK *ᵥ ucert ⟨6, by decide⟩ =
    fun k => if k = ⟨6, by decide⟩ then (if (⟨6, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 7` (computation). -/
theorem CK_mulVec_ucert_7 : CK *ᵥ ucert ⟨7, by decide⟩ =
    fun k => if k = ⟨7, by decide⟩ then (if (⟨7, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 8` (computation). -/
theorem CK_mulVec_ucert_8 : CK *ᵥ ucert ⟨8, by decide⟩ =
    fun k => if k = ⟨8, by decide⟩ then (if (⟨8, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 9` (computation). -/
theorem CK_mulVec_ucert_9 : CK *ᵥ ucert ⟨9, by decide⟩ =
    fun k => if k = ⟨9, by decide⟩ then (if (⟨9, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 10` (computation). -/
theorem CK_mulVec_ucert_10 : CK *ᵥ ucert ⟨10, by decide⟩ =
    fun k => if k = ⟨10, by decide⟩ then (if (⟨10, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 11` (computation). -/
theorem CK_mulVec_ucert_11 : CK *ᵥ ucert ⟨11, by decide⟩ =
    fun k => if k = ⟨11, by decide⟩ then (if (⟨11, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 12` (computation). -/
theorem CK_mulVec_ucert_12 : CK *ᵥ ucert ⟨12, by decide⟩ =
    fun k => if k = ⟨12, by decide⟩ then (if (⟨12, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 13` (computation). -/
theorem CK_mulVec_ucert_13 : CK *ᵥ ucert ⟨13, by decide⟩ =
    fun k => if k = ⟨13, by decide⟩ then (if (⟨13, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 14` (computation). -/
theorem CK_mulVec_ucert_14 : CK *ᵥ ucert ⟨14, by decide⟩ =
    fun k => if k = ⟨14, by decide⟩ then (if (⟨14, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 15` (computation). -/
theorem CK_mulVec_ucert_15 : CK *ᵥ ucert ⟨15, by decide⟩ =
    fun k => if k = ⟨15, by decide⟩ then (if (⟨15, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 16` (computation). -/
theorem CK_mulVec_ucert_16 : CK *ᵥ ucert ⟨16, by decide⟩ =
    fun k => if k = ⟨16, by decide⟩ then (if (⟨16, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 17` (computation). -/
theorem CK_mulVec_ucert_17 : CK *ᵥ ucert ⟨17, by decide⟩ =
    fun k => if k = ⟨17, by decide⟩ then (if (⟨17, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 18` (computation). -/
theorem CK_mulVec_ucert_18 : CK *ᵥ ucert ⟨18, by decide⟩ =
    fun k => if k = ⟨18, by decide⟩ then (if (⟨18, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `CK_mulVec_ucert` for `r = 19` (computation). -/
theorem CK_mulVec_ucert_19 : CK *ᵥ ucert ⟨19, by decide⟩ =
    fun k => if k = ⟨19, by decide⟩ then (if (⟨19, by decide⟩ : Fin 20) = detIdx then 4 else 2) else 0 := by
  ext k; fin_cases k <;> simp [CK, ucert, detIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Row 0 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_0 : (CK * Eexp) ⟨0, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 1 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_1 : (CK * Eexp) ⟨1, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 2 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_2 : (CK * Eexp) ⟨2, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 3 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_3 : (CK * Eexp) ⟨3, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 4 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_4 : (CK * Eexp) ⟨4, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 5 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_5 : (CK * Eexp) ⟨5, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 6 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_6 : (CK * Eexp) ⟨6, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 7 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_7 : (CK * Eexp) ⟨7, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 8 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_8 : (CK * Eexp) ⟨8, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 9 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_9 : (CK * Eexp) ⟨9, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 10 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_10 : (CK * Eexp) ⟨10, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 11 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_11 : (CK * Eexp) ⟨11, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 12 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_12 : (CK * Eexp) ⟨12, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 13 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_13 : (CK * Eexp) ⟨13, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 14 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_14 : (CK * Eexp) ⟨14, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 15 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_15 : (CK * Eexp) ⟨15, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 16 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_16 : (CK * Eexp) ⟨16, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 17 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_17 : (CK * Eexp) ⟨17, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 18 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_18 : (CK * Eexp) ⟨18, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Row 19 of `CK * Eexp = 0` (computation). -/
theorem CK_mul_Eexp_row_19 : (CK * Eexp) ⟨19, by decide⟩ = 0 := by
  ext j; fin_cases j <;> simp [CK, Eexp, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Lemma (P1, computation).** The certificate: `CK u_r = 2 e_r` for `r ≠ detIdx` and
`CK u_det = 4 e_det` (exact computation).

Proof plan: `ext k`; `fin_cases r <;> fin_cases k <;> simp [CK, ucert, Matrix.mulVec, dotProduct,
Fin.sum_univ_succ]` (400 integer sums of 30 terms), or one lemma per `r`. No big `decide`. -/
theorem CK_mulVec_ucert (r : Fin 20) :
    CK *ᵥ ucert r = fun k => if k = r then (if r = detIdx then 4 else 2) else 0 :=
  match r with
  | ⟨0, _⟩ => CK_mulVec_ucert_0
  | ⟨1, _⟩ => CK_mulVec_ucert_1
  | ⟨2, _⟩ => CK_mulVec_ucert_2
  | ⟨3, _⟩ => CK_mulVec_ucert_3
  | ⟨4, _⟩ => CK_mulVec_ucert_4
  | ⟨5, _⟩ => CK_mulVec_ucert_5
  | ⟨6, _⟩ => CK_mulVec_ucert_6
  | ⟨7, _⟩ => CK_mulVec_ucert_7
  | ⟨8, _⟩ => CK_mulVec_ucert_8
  | ⟨9, _⟩ => CK_mulVec_ucert_9
  | ⟨10, _⟩ => CK_mulVec_ucert_10
  | ⟨11, _⟩ => CK_mulVec_ucert_11
  | ⟨12, _⟩ => CK_mulVec_ucert_12
  | ⟨13, _⟩ => CK_mulVec_ucert_13
  | ⟨14, _⟩ => CK_mulVec_ucert_14
  | ⟨15, _⟩ => CK_mulVec_ucert_15
  | ⟨16, _⟩ => CK_mulVec_ucert_16
  | ⟨17, _⟩ => CK_mulVec_ucert_17
  | ⟨18, _⟩ => CK_mulVec_ucert_18
  | ⟨19, _⟩ => CK_mulVec_ucert_19
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- **Lemma (P1, computation).** `CK Eexp = 0` (rescaling lifts does not change the identities;
exact computation). Proof plan: as `CK_mulVec_ucert`, per column. -/
theorem CK_mul_Eexp_int : CK * Eexp = 0 := by
  funext i
  exact match i with
  | ⟨0, _⟩ => CK_mul_Eexp_row_0
  | ⟨1, _⟩ => CK_mul_Eexp_row_1
  | ⟨2, _⟩ => CK_mul_Eexp_row_2
  | ⟨3, _⟩ => CK_mul_Eexp_row_3
  | ⟨4, _⟩ => CK_mul_Eexp_row_4
  | ⟨5, _⟩ => CK_mul_Eexp_row_5
  | ⟨6, _⟩ => CK_mul_Eexp_row_6
  | ⟨7, _⟩ => CK_mul_Eexp_row_7
  | ⟨8, _⟩ => CK_mul_Eexp_row_8
  | ⟨9, _⟩ => CK_mul_Eexp_row_9
  | ⟨10, _⟩ => CK_mul_Eexp_row_10
  | ⟨11, _⟩ => CK_mul_Eexp_row_11
  | ⟨12, _⟩ => CK_mul_Eexp_row_12
  | ⟨13, _⟩ => CK_mul_Eexp_row_13
  | ⟨14, _⟩ => CK_mul_Eexp_row_14
  | ⟨15, _⟩ => CK_mul_Eexp_row_15
  | ⟨16, _⟩ => CK_mul_Eexp_row_16
  | ⟨17, _⟩ => CK_mul_Eexp_row_17
  | ⟨18, _⟩ => CK_mul_Eexp_row_18
  | ⟨19, _⟩ => CK_mul_Eexp_row_19
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- `CK Eexp = 0` over `ℝ`. -/
theorem CK_mul_Eexp : CKr * Er = 0 := by
  have h : CKr * Er = (CK * Eexp).map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul]; rfl
  rw [h, CK_mul_Eexp_int]; ext i j; simp

/-- **Lemma (P1, computation).** `CK L24 = 0` and `CK L35 = 0` (closed forms have zero periods on
closed surfaces; exact computation). -/
theorem CK_mulVec_L_rat : (CK.map (Int.cast : ℤ → ℚ)) *ᵥ L24 = 0 ∧
    (CK.map (Int.cast : ℤ → ℚ)) *ᵥ L35 = 0 := by
  constructor <;> ext k <;> fin_cases k <;>
    simp [CK, L24, L35, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- `CK L24 = 0`, `CK L35 = 0` over `ℝ`. -/
theorem CK_mulVec_L : CKr *ᵥ L24r = 0 ∧ CKr *ᵥ L35r = 0 := by
  have key : ∀ x : Fin 30 → ℚ, CKr *ᵥ (fun j => (x j : ℝ)) =
      fun k => (((CK.map (Int.cast : ℤ → ℚ)) *ᵥ x) k : ℝ) := by
    intro x; ext k; simp [CKr, Matrix.mulVec, dotProduct]
  obtain ⟨h1, h2⟩ := CK_mulVec_L_rat
  constructor
  · show CKr *ᵥ (fun j => (L24 j : ℝ)) = 0
    rw [key, h1]; ext k; simp
  · show CKr *ᵥ (fun j => (L35 j : ℝ)) = 0
    rw [key, h2]; ext k; simp

/-- **Lemma (P1, computation).** `wa = Eexp ta + L24/4` and `wb = Eexp tb + L35/4` over `ℝ`
(exact computation). Proof plan: `ext j; fin_cases j <;> simp [...] <;> norm_num`. -/
theorem w_eq_rat : (fun j => (wa j : ℚ)) = (Eexp.map (Int.cast : ℤ → ℚ)) *ᵥ ta + (1 / 4 : ℚ) • L24 ∧
    (fun j => (wb j : ℚ)) = (Eexp.map (Int.cast : ℤ → ℚ)) *ᵥ tb + (1 / 4 : ℚ) • L35 := by
  constructor <;> ext k <;> fin_cases k <;>
    simp [wa, wb, ta, tb, Eexp, L24, L35, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- `wa = Eexp ta + L24/4`, `wb = Eexp tb + L35/4` over `ℝ`. -/
theorem w_eq : (fun j => (wa j : ℝ)) = Er *ᵥ (fun i => (ta i : ℝ)) + (1 / 4 : ℝ) • L24r ∧
    (fun j => (wb j : ℝ)) = Er *ᵥ (fun i => (tb i : ℝ)) + (1 / 4 : ℝ) • L35r := by
  obtain ⟨h1, h2⟩ := w_eq_rat
  constructor
  · ext j
    have := congrArg (fun f : Fin 30 → ℚ => (f j : ℝ)) h1
    simpa [Er, L24r, Matrix.mulVec, dotProduct] using this
  · ext j
    have := congrArg (fun f : Fin 30 → ℚ => (f j : ℝ)) h2
    simpa [Er, L35r, Matrix.mulVec, dotProduct] using this

/-- Explicit left-inverse data for `ker CK`: `Er N1r + L24 αᵀ + L35 βᵀ + Rm CK = 1`,
exact computation. -/
noncomputable def N1r : Matrix (Fin 8) (Fin 30) ℝ :=
  !![(1/2), 0, 0, 0, 0, 0, (-6/19), (-1/4), 0, 0, 0, (1/4), (1/4), 0, (-1/4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, (1/2), (1/2), 0, 0, 0, (-1/2), (-1/2), 0, 0, (-29/34), (1/4), (1/4), 0, (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, (-1/2), 0, -1, (-3/2), 0, 0, (-353/374), (1/2), (1/2), 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, (1/2), 0, 0, (1/2), 0, 0, (89/374), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (17/247), (-1/2), 0, 0, 0, (1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (74/247), 0, 0, 0, 0, 0, (1/2), 0, (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- See `N1r`. -/
noncomputable def alphaR : Fin 30 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- See `N1r`. -/
noncomputable def betaR : Fin 30 → ℝ := ![0, 0, 0, 0, 0, 0, (1/4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- A right inverse of `CK` over `ℚ` (columns `u_r/2`, `u_det/4`). -/
noncomputable def Rmr : Matrix (Fin 30) (Fin 20) ℝ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 1, 0, 1, (1/2), -3, 1, -1, -1, (-5/2), 3, (-3/2), 0, (-3/4), 0, -1, 0, -2, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (1/2), 0, 0, 0, 0, (-1/2), 0, (-1/2), (-1/4), 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, (1/2), 0, (1/2), 0, (-1/4), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, (1/2), 0, 0, 1, 0, (3/2), 0, (3/2), 0, (-3/4), (-1/2), (1/2), (1/2), 2, (3/2);
    0, 0, 0, 0, 0, (1/2), 0, 0, 0, 1, (-1/2), 0, (-1/2), 0, (9/4), (1/2), (-1/2), (-1/2), -1, (1/2);
    0, 0, 0, -1, 0, (1/2), 0, 0, 0, 0, (-1/2), 0, (-1/2), 0, (9/4), (3/2), (-1/2), (-1/2), -1, (-1/2);
    0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, (1/2), 0, (1/2), 0, (-1/4), (-1/2), (-1/2), (1/2), 0, (1/2);
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, (-1/2), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, (-1/2);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2);
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/2), 0, 0, 0, 0, 0]

/-- The matrix `Er N1r + L24 αᵀ + L35 βᵀ + Rm CK`. -/
noncomputable def kerMat : Matrix (Fin 30) (Fin 30) ℝ :=
  Er * N1r + Matrix.of (fun j k => L24r j * alphaR k + L35r j * betaR k) + Rmr * CKr

/-- Row 0 of `kerId` (computation). -/
theorem kerId_row_0 : kerMat ⟨0, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨0, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 1 of `kerId` (computation). -/
theorem kerId_row_1 : kerMat ⟨1, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨1, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 2 of `kerId` (computation). -/
theorem kerId_row_2 : kerMat ⟨2, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨2, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 3 of `kerId` (computation). -/
theorem kerId_row_3 : kerMat ⟨3, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨3, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 4 of `kerId` (computation). -/
theorem kerId_row_4 : kerMat ⟨4, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨4, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 5 of `kerId` (computation). -/
theorem kerId_row_5 : kerMat ⟨5, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨5, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 6 of `kerId` (computation). -/
theorem kerId_row_6 : kerMat ⟨6, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨6, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 7 of `kerId` (computation). -/
theorem kerId_row_7 : kerMat ⟨7, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨7, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 8 of `kerId` (computation). -/
theorem kerId_row_8 : kerMat ⟨8, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨8, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 9 of `kerId` (computation). -/
theorem kerId_row_9 : kerMat ⟨9, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨9, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 10 of `kerId` (computation). -/
theorem kerId_row_10 : kerMat ⟨10, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨10, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 11 of `kerId` (computation). -/
theorem kerId_row_11 : kerMat ⟨11, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨11, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 12 of `kerId` (computation). -/
theorem kerId_row_12 : kerMat ⟨12, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨12, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 13 of `kerId` (computation). -/
theorem kerId_row_13 : kerMat ⟨13, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨13, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 14 of `kerId` (computation). -/
theorem kerId_row_14 : kerMat ⟨14, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨14, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 15 of `kerId` (computation). -/
theorem kerId_row_15 : kerMat ⟨15, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨15, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 16 of `kerId` (computation). -/
theorem kerId_row_16 : kerMat ⟨16, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨16, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 17 of `kerId` (computation). -/
theorem kerId_row_17 : kerMat ⟨17, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨17, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 18 of `kerId` (computation). -/
theorem kerId_row_18 : kerMat ⟨18, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨18, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 19 of `kerId` (computation). -/
theorem kerId_row_19 : kerMat ⟨19, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨19, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 20 of `kerId` (computation). -/
theorem kerId_row_20 : kerMat ⟨20, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨20, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 21 of `kerId` (computation). -/
theorem kerId_row_21 : kerMat ⟨21, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨21, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 22 of `kerId` (computation). -/
theorem kerId_row_22 : kerMat ⟨22, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨22, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 23 of `kerId` (computation). -/
theorem kerId_row_23 : kerMat ⟨23, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨23, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 24 of `kerId` (computation). -/
theorem kerId_row_24 : kerMat ⟨24, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨24, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 25 of `kerId` (computation). -/
theorem kerId_row_25 : kerMat ⟨25, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨25, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 26 of `kerId` (computation). -/
theorem kerId_row_26 : kerMat ⟨26, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨26, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 27 of `kerId` (computation). -/
theorem kerId_row_27 : kerMat ⟨27, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨27, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 28 of `kerId` (computation). -/
theorem kerId_row_28 : kerMat ⟨28, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨28, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- Row 29 of `kerId` (computation). -/
theorem kerId_row_29 : kerMat ⟨29, by decide⟩ = (1 : Matrix (Fin 30) (Fin 30) ℝ) ⟨29, by decide⟩ := by
  ext k; fin_cases k <;>
    simp [kerMat, Er, CKr, N1r, alphaR, betaR, Rmr, L24r, L35r, L24, L35, Eexp, CK, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] <;> (try norm_num) <;>
    (try simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]) <;> (try norm_num)

/-- `Er N1r + L24 αᵀ + L35 βᵀ + Rm CK = 1` (this proves `ker CK ⊆ span(Er, L24, L35)`). -/
theorem kerMat_eq_one : kerMat = 1 := by
  funext j
  exact match j with
  | ⟨0, _⟩ => kerId_row_0
  | ⟨1, _⟩ => kerId_row_1
  | ⟨2, _⟩ => kerId_row_2
  | ⟨3, _⟩ => kerId_row_3
  | ⟨4, _⟩ => kerId_row_4
  | ⟨5, _⟩ => kerId_row_5
  | ⟨6, _⟩ => kerId_row_6
  | ⟨7, _⟩ => kerId_row_7
  | ⟨8, _⟩ => kerId_row_8
  | ⟨9, _⟩ => kerId_row_9
  | ⟨10, _⟩ => kerId_row_10
  | ⟨11, _⟩ => kerId_row_11
  | ⟨12, _⟩ => kerId_row_12
  | ⟨13, _⟩ => kerId_row_13
  | ⟨14, _⟩ => kerId_row_14
  | ⟨15, _⟩ => kerId_row_15
  | ⟨16, _⟩ => kerId_row_16
  | ⟨17, _⟩ => kerId_row_17
  | ⟨18, _⟩ => kerId_row_18
  | ⟨19, _⟩ => kerId_row_19
  | ⟨20, _⟩ => kerId_row_20
  | ⟨21, _⟩ => kerId_row_21
  | ⟨22, _⟩ => kerId_row_22
  | ⟨23, _⟩ => kerId_row_23
  | ⟨24, _⟩ => kerId_row_24
  | ⟨25, _⟩ => kerId_row_25
  | ⟨26, _⟩ => kerId_row_26
  | ⟨27, _⟩ => kerId_row_27
  | ⟨28, _⟩ => kerId_row_28
  | ⟨29, _⟩ => kerId_row_29
  | ⟨n + 30, h⟩ => absurd h (by omega)

/-- **`ker CK = Eexp ℝ⁸ ⊕ ℝ L24 ⊕ ℝ L35`**, proved from the explicit identity
`kerMat_eq_one`.

Proof plan: by `CK_mulVec_ucert`, `CK` maps onto `ℚ²⁰` (`u_r/2` resp. `u_det/4` are preimages of
`e_r`), so `finrank (ker CKr) = 30 − 20 = 10` (`LinearMap.finrank_range_add_finrank_ker` for
`Matrix.mulVecLin CKr`). The 10 vectors (columns of `Er`, `L24r`, `L35r`) lie in the kernel
(`CK_mul_Eexp`, `CK_mulVec_L`) and are linearly independent (an explicit `10×10` minor with nonzero
determinant, exact computation: rank 10). A linearly independent family of
`finrank` many vectors spans (`linearIndependent_iff_card_eq_finrank_span`, `Submodule.eq_of_le_of_finrank_eq`). -/
theorem ker_CK (x : Fin 30 → ℝ) (hx : CKr *ᵥ x = 0) :
    ∃ (t : Fin 8 → ℝ) (a b : ℝ), x = Er *ᵥ t + a • L24r + b • L35r := by
  refine ⟨N1r *ᵥ x, alphaR ⬝ᵥ x, betaR ⬝ᵥ x, ?_⟩
  have h1 : x = kerMat *ᵥ x := by rw [kerMat_eq_one, Matrix.one_mulVec]
  rw [kerMat, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero, add_zero] at h1
  conv_lhs => rw [h1]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- `CK (Σ_r c_r u_r) = 2v` whenever `c_r = v_r` for `r ≠ det` and `2 c_det = v_det` (from the
certificate `CK_mulVec_ucert`). -/
theorem CK_mulVec_comb (v c : Fin 20 → ℤ) (hc : ∀ r, r ≠ detIdx → c r = v r)
    (hdet : 2 * c detIdx = v detIdx) :
    CK *ᵥ (∑ r, c r • ucert r) = 2 • v := by
  ext k
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, CK_mulVec_ucert, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_zero]
  by_cases hk : k = detIdx
  · subst hk; simp; linarith [hdet]
  · simp [hk, hc k hk]; ring

/-- **Algebraic core**. Let `ℓ ∈ ℝ³⁰` be the vector of
periods `(1/2πg_s)∫_{D_j} F/4` of the relator discs. If all identity periods `(CK ℓ)_k` are integers
(Lemma A) and the detector period is even (Lemma A + the count `I = 2`), then
`2ℓ = u + Eexp t + a L24 + b L35` with `u` integral and `|a|, |b| ≤ 1/8`. -/
theorem algebraic_core (ℓ : Fin 30 → ℝ) (hint : ∀ k, ∃ n : ℤ, (CKr *ᵥ ℓ) k = n)
    (hdet : ∃ m : ℤ, (CKr *ᵥ ℓ) detIdx = 2 * m) :
    ∃ (u : Fin 30 → ℤ) (t : Fin 8 → ℝ) (a b : ℝ), |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧
      (2 : ℝ) • ℓ = (fun j => (u j : ℝ)) + Er *ᵥ t + a • L24r + b • L35r := by
  choose v hv using hint
  obtain ⟨m, hm⟩ := hdet
  have hvdet : v detIdx = 2 * m := by
    have h := (hv detIdx).symm.trans hm
    exact_mod_cast h
  let c : Fin 20 → ℤ := fun r => if r = detIdx then m else v r
  have hc : ∀ r, r ≠ detIdx → c r = v r := fun r hr => by simp [c, hr]
  have hcd : 2 * c detIdx = v detIdx := by simp [c, hvdet]
  let u₀ : Fin 30 → ℤ := ∑ r, c r • ucert r
  have hu₀ : CK *ᵥ u₀ = 2 • v := CK_mulVec_comb v c hc hcd
  have hcast : CKr *ᵥ (fun j => (u₀ j : ℝ)) = (2 : ℝ) • (CKr *ᵥ ℓ) := by
    ext k
    have h1 : (CKr *ᵥ fun j => (u₀ j : ℝ)) k = ((CK *ᵥ u₀) k : ℝ) := by
      simp [CKr, Matrix.mulVec, dotProduct]
    rw [h1, hu₀]
    simp [hv k]
  have hker : CKr *ᵥ ((2 : ℝ) • ℓ - fun j => (u₀ j : ℝ)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hcast, sub_self]
  obtain ⟨t, a, b, hx⟩ := ker_CK _ hker
  obtain ⟨hwa, hwb⟩ := w_eq
  refine ⟨u₀ + round (4 * a) • wa + round (4 * b) • wb,
    t - ((round (4 * a) : ℤ) : ℝ) • (fun i => (ta i : ℝ)) - ((round (4 * b) : ℤ) : ℝ) • (fun i => (tb i : ℝ)),
    a - (round (4 * a) : ℝ) / 4, b - (round (4 * b) : ℝ) / 4, ?_, ?_, ?_⟩
  · have h := abs_sub_round (4 * a)
    rw [show a - (round (4 * a) : ℝ) / 4 = (4 * a - round (4 * a)) / 4 by ring, abs_div]
    norm_num; linarith
  · have h := abs_sub_round (4 * b)
    rw [show b - (round (4 * b) : ℝ) / 4 = (4 * b - round (4 * b)) / 4 by ring, abs_div]
    norm_num; linarith
  · ext j
    have h2 := congrFun hx j
    have ha := congrFun hwa j
    have hb := congrFun hwb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Int.cast_add, Int.cast_mul] at h2 ha hb ⊢
    linear_combination h2 - (round (4 * a) : ℝ) * ha - (round (4 * b) : ℝ) * hb


end EinsteinSmallDiameter.Construction.PrequantumCert
