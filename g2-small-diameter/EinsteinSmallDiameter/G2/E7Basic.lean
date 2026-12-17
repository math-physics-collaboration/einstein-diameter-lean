import EinsteinSmallDiameter.MainStatement
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basic API for `E7 = ℝ⁷`

`EinsteinSmallDiameter.E7` is a `def` wrapping `EuclideanSpace ℝ (Fin 7)`.  This file gives the
coordinate functionals, the standard basis, the inner product in coordinates, and a constructor
from coordinate functions.  Index convention: `Fin 7` indices `0,…,6` are the indices `0,…,6` of
the coframe `e^0,…,e^6` (see `StandardCoeff.lean`).
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace E7

/-- The `i`-th coordinate functional `u ↦ uⁱ` on `ℝ⁷` (the covector `e^i` of the standard
coframe). -/
noncomputable def coord (i : Fin 7) : E7 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ)

/-- The vector of `ℝ⁷` with the given coordinates. -/
def ofFun (f : Fin 7 → ℝ) : E7 := WithLp.toLp 2 f

/-- The standard basis vector `eᵢ` (`i`-th coordinate `1`, the others `0`). -/
noncomputable def e (i : Fin 7) : E7 := ofFun (fun j => if j = i then 1 else 0)

@[simp] theorem coord_ofFun (f : Fin 7 → ℝ) (i : Fin 7) : coord i (ofFun f) = f i := rfl

@[ext] theorem ext {u v : E7} (h : ∀ i, coord i u = coord i v) : u = v := by
  have : (show EuclideanSpace ℝ (Fin 7) from u) = (show EuclideanSpace ℝ (Fin 7) from v) :=
    PiLp.ext h
  exact this

theorem ofFun_coord (u : E7) : ofFun (fun i => coord i u) = u := ext (fun i => by simp)

@[simp] theorem coord_e (i j : Fin 7) : coord j (e i) = if j = i then 1 else 0 := rfl

@[simp] theorem coord_add (i : Fin 7) (u v : E7) : coord i (u + v) = coord i u + coord i v :=
  map_add _ _ _

@[simp] theorem coord_smul (i : Fin 7) (c : ℝ) (u : E7) : coord i (c • u) = c * coord i u :=
  map_smul _ _ _

/-- `⟪u, v⟫ = ∑ᵢ uⁱ vⁱ`: the Euclidean inner product in coordinates. -/
theorem inner_eq (u v : E7) : ⟪u, v⟫ = ∑ i, coord i u * coord i v := by
  have : ⟪u, v⟫ = ⟪(show EuclideanSpace ℝ (Fin 7) from u), (show EuclideanSpace ℝ (Fin 7) from v)⟫ :=
    rfl
  rw [this, PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [coord]
  simp [mul_comm]
  rfl

/-- `‖u‖² = ∑ᵢ (uⁱ)²`. -/
theorem norm_sq_eq (u : E7) : ‖u‖ ^ 2 = ∑ i, coord i u * coord i u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

theorem inner_e_left (i : Fin 7) (u : E7) : ⟪e i, u⟫ = coord i u := by
  simp [inner_eq]

theorem inner_e_right (u : E7) (i : Fin 7) : ⟪u, e i⟫ = coord i u := by
  simp [inner_eq]

/-- A vector is the sum of its coordinates times the basis vectors. -/
theorem eq_sum_e (u : E7) : u = ∑ i, coord i u • e i := by
  ext j; simp [map_sum, Finset.sum_ite_eq]

end E7
end EinsteinSmallDiameter
