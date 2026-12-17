import EinsteinSmallDiameter.Existence.ChartSystemFactor
import EinsteinSmallDiameter.Existence.SolvInstSymbSqLin

/-!
# Square-ization, model level (item 5)

At a positive background `w` and a nonzero covector `ξ`, the symbol `ζ ↦ ∑ⱼ ξⱼ symDT w j ζ` of the
system `𝒟_𝖳 = (dη, d(⋆Sη), 𝔤*(𝖳η))` is injective on `Λ³` (factor identity `symKw_factor`,
`SolvInstSymbSqLin.symAt_injective`).
-/
open scoped RealInnerProductSpace
open Module exteriorPower TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7
local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)

/-- `ξᵀ G_w ξ > 0` for `ξ ≠ 0` (it is `|ξ ∘ F⁻¹|²`). -/
theorem sq_symGw_quad_pos (w : Alt 3) (ξ : Fin 7 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, symGw w i j * ξ i * ξ j := by
  set F := frame w
  have hq : ∑ i, ∑ j, symGw w i j * ξ i * ξ j =
      ∑ l, (∑ i, ξ i * E7.coord i (F.symm (E7.e l))) ^ 2 :=
    fac_quad (fun i l => E7.coord i (F.symm (E7.e l))) ξ
  rw [hq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => hξ ?_
  have h1 : ∀ l, ∑ i, ξ i * E7.coord i (F.symm (E7.e l)) = 0 := fun l =>
    pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).1 h0.symm l (Finset.mem_univ l))
  -- the functional `v ↦ ∑ ξ i coord i v` vanishes on `F.symm (e l)`, hence everywhere
  have h2 : ∀ v : E7, ∑ i, ξ i * E7.coord i v = 0 := by
    intro v
    obtain ⟨u, rfl⟩ := F.symm.surjective v
    have hu := E7.eq_sum_e u
    have : ∑ i, ξ i * E7.coord i (F.symm u) = ∑ l, E7.coord l u * ∑ i, ξ i * E7.coord i (F.symm (E7.e l)) := by
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [this]
    exact Finset.sum_eq_zero fun l _ => by rw [h1 l, mul_zero]
  funext k
  have := h2 (E7.e k)
  simpa [E7.coord_e, Finset.sum_ite_eq] using this

/-- **(5), model level.** At a positive `w` and `ξ ≠ 0` the symbol `ζ ↦ ∑ⱼ ξⱼ symDT w j ζ` of the
system `𝒟_𝖳` is injective on `Λ³`. -/
theorem sq_symDT_injective (w : Alt 3) (hw : IsPositive w) (ξ : Fin 7 → ℝ) (hξ : ξ ≠ 0) :
    Function.Injective (fun ζ : Alt 3 => ∑ j, ξ j • symDT w j ζ) := by
  let A : Fin 7 → V35 →ₗ[ℝ] W63 := fun j =>
    { toFun := fun v => cg₀ (symDT w j (cf₀.symm v))
      map_add' := fun a b => by
        rw [map_add, (symDT_linear hw j 0).1.map_add, map_add]
      map_smul' := fun c a => by
        rw [map_smul, (symDT_linear hw j 0).1.map_smul, map_smul]
        rfl }
  let K : Fin 7 → W63 →ₗ[ℝ] V35 := fun j => (symKw w j : W63 →ₗ[ℝ] V35)
  have hfac : ∀ i j v, K i (A j v) + K j (A i v) = (2 * symGw w i j) • v :=
    fun i j v => symKw_factor w hw i j v
  have hq : SolvSymbSqLin.quad (symGw w) ξ ≠ 0 :=
    (sq_symGw_quad_pos w ξ hξ).ne'
  have hinj := SolvSymbSqLin.symAt_injective A K (symGw w) hfac hq
  intro a b hab
  have hab' : SolvSymbSqLin.symAt A ξ (cf₀ a) = SolvSymbSqLin.symAt A ξ (cf₀ b) := by
    have e : ∀ c : Alt 3, SolvSymbSqLin.symAt A ξ (cf₀ c) =
        cg₀ (∑ j, ξ j • symDT w j c) := by
      intro c
      simp only [SolvSymbSqLin.symAt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        A, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.symm_apply_apply]
    rw [e, e]
    exact congrArg cg₀ hab
  have := hinj hab'
  exact cf₀.injective this

end Existence
end EinsteinSmallDiameter
