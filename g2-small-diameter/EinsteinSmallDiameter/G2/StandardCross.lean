import EinsteinSmallDiameter.G2.StandardForm
import EinsteinSmallDiameter.G2.StandardCoeffIdentities

/-!
# The cross product of `φ₀` and the metric identities

The cross product `u × v` on `ℝ⁷` defined by `⟪u × v, w⟫ = φ₀(u,v,w)` (`inner_cross`, `cross_unique`),
with the identities of our conventions:
`|u×v|² = |u|²|v|² - ⟪u,v⟫²` (`norm_cross_sq`), `u×(u×v) = ⟪u,v⟫u - |u|²v` (`cross_cross`; the sign
is `-|u|²v`, determined by exact expansion in coordinates), and the recovery of the metric from
`φ₀`, `∑ᵢⱼ φ₀(u,eᵢ,eⱼ) φ₀(v,eᵢ,eⱼ) = 6⟪u,v⟫` (`metric_from_phi`), which is the pointwise form
of the rule `(ι_u φ)∧(ι_v φ)∧φ = 6 g(u,v) vol`'s normalisation.

The proofs of the first two are exact coordinate expansions (`simp` then `ring`); the third uses
`phiC_contract_two`.
-/
open scoped RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace G2
open E7

/-- The cross product `u × v` of `ℝ⁷` with `(u × v)ᵏ = ∑ᵢⱼ φᵢⱼₖ uⁱ vʲ`; by `inner_cross`, `⟪u × v, w⟫ = φ₀(u,v,w)`. -/
noncomputable def cross (u v : E7) : E7 :=
  ofFun fun k => ∑ i, ∑ j, (phiC i j k : ℝ) * coord i u * coord j v

/-- Coordinates of the cross product. -/
theorem coord_cross (u v : E7) (k : Fin 7) :
    coord k (cross u v) = ∑ i, ∑ j, (phiC i j k : ℝ) * coord i u * coord j v := rfl

/-- `⟪u × v, w⟫ = φ₀(u,v,w)`: the defining property of the cross product. -/
theorem inner_cross (u v w : E7) : ⟪cross u v, w⟫ = phi0 ![u, v, w] := by
  rw [phi0_apply, inner_eq]
  simp only [coord_cross, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  

/-- `⟪u×v, u×v⟫ = ‖u‖²‖v‖² - ⟪u,v⟫²` (Lagrange identity for the `G₂` cross product). -/
theorem norm_cross_sq (u v : E7) : ⟪cross u v, cross u v⟫ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [inner_eq, norm_sq_eq, norm_sq_eq, inner_eq]
  simp only [coord_cross, Fin.sum_univ_seven, phiC]
  simp
  ring

/-- `u × (u × v) = ⟪u,v⟫ u - ‖u‖² v`. -/
theorem cross_cross (u v : E7) : cross u (cross u v) = ⟪u, v⟫ • u - ‖u‖ ^ 2 • v := by
  ext k
  rw [inner_eq, norm_sq_eq]
  simp only [coord_cross, Fin.sum_univ_seven, phiC]
  fin_cases k <;> simp <;> ring


/-- `φ₀(u, eᵢ, eⱼ) = ∑ₐ φₐᵢⱼ uᵃ`. -/
theorem phi0_u_e (u : E7) (i j : Fin 7) :
    phi0 ![u, e i, e j] = ∑ a, (phiC a i j : ℝ) * coord a u := by
  rw [phi0_apply]
  simp

/-- `phiC_contract_two` over `ℝ`: `∑ᵢⱼ φₐᵢⱼ φᵦᵢⱼ = 6 δₐᵦ`. -/
theorem phiR_contract_two (a b : Fin 7) :
    ∑ i, ∑ j, (phiC a i j : ℝ) * phiC b i j = 6 * (if a = b then 1 else 0) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (phiC_contract_two a b)
  simp only [dl] at h
  push_cast at h
  rw [h]

/-- The metric is recovered from `φ₀`: `∑ᵢⱼ φ₀(u,eᵢ,eⱼ) φ₀(v,eᵢ,eⱼ) = 6 ⟪u,v⟫`. -/
theorem metric_from_phi (u v : E7) :
    ∑ i, ∑ j, phi0 ![u, e i, e j] * phi0 ![v, e i, e j] = 6 * ⟪u, v⟫ := by
  simp only [phi0_u_e, Finset.sum_mul_sum]
  calc ∑ i, ∑ j, ∑ a, ∑ b, (phiC a i j : ℝ) * coord a u * ((phiC b i j : ℝ) * coord b v)
      = ∑ a, ∑ b, ∑ i, ∑ j, (phiC a i j : ℝ) * coord a u * ((phiC b i j : ℝ) * coord b v) := by
        calc _ = ∑ i, ∑ a, ∑ j, ∑ b, (phiC a i j : ℝ) * coord a u * ((phiC b i j : ℝ) * coord b v) :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = ∑ a, ∑ i, ∑ j, ∑ b, (phiC a i j : ℝ) * coord a u * ((phiC b i j : ℝ) * coord b v) :=
              Finset.sum_comm
          _ = ∑ a, ∑ i, ∑ b, ∑ j, (phiC a i j : ℝ) * coord a u * ((phiC b i j : ℝ) * coord b v) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
          _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ b, (∑ i, ∑ j, (phiC a i j : ℝ) * phiC b i j) * (coord a u * coord b v) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = 6 * ⟪u, v⟫ := by
        simp only [phiR_contract_two, inner_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp [Finset.sum_ite_eq]
/-- The cross product is determined by `⟪x, w⟫ = φ₀(u,v,w)` for all `w`. -/
theorem cross_unique (u v x : E7) (h : ∀ w, ⟪x, w⟫ = phi0 ![u, v, w]) : x = cross u v := by
  ext k
  have h1 := h (e k)
  have h2 := inner_cross u v (e k)
  rw [inner_e_right] at h1 h2
  rw [h1, h2]

/-- `u × v` is orthogonal to `u`. -/
theorem inner_cross_self_left (u v : E7) : ⟪cross u v, u⟫ = 0 := by
  rw [inner_cross]
  exact phi0.map_eq_zero_of_eq' _ (0 : Fin 3) 2 (by simp) (by decide)

/-- `u × v` is orthogonal to `v`. -/
theorem inner_cross_self_right (u v : E7) : ⟪cross u v, v⟫ = 0 := by
  rw [inner_cross]
  exact phi0.map_eq_zero_of_eq' _ (1 : Fin 3) 2 (by simp) (by decide)

end G2
end EinsteinSmallDiameter
