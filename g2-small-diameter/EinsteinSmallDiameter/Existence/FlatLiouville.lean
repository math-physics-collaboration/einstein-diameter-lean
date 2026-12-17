import EinsteinSmallDiameter.Existence.DTFactor
import EinsteinSmallDiameter.Existence.DiracFactor
import EinsteinSmallDiameter.Existence.GenericLiouville
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The flat Liouville proposition for `𝒟_{𝖳,0}` and `𝔻̂₀` (on the flat models)

A *Dirac table* is a constant-coefficient first-order system `𝒜 = ∑ⱼ Aⱼ∂ⱼ` on `ℝ⁷` with a
first-order left factor of the Laplacian, `KᵢAⱼ + KⱼAᵢ = 2δᵢⱼ`, given by rational matrices.
Instances: `dTTable` (`𝒟_𝖳` at `φ₀`, 35 unknowns, 63 equations; `DTFactor.lean`) and `dhatTable`
(`𝔻̂` at `φ₀`, 8 unknowns; `DiracFactor.lean`).

The flat blow-up models are `ℝⁿ × ℝ^{7-n}` with fields invariant along the collapsed
`ℝ^{7-n}`: in a `G₂`-frame of `φ₀`, the non-collapsed directions are an orthonormal family
`v₀,…,v_{n-1}` of `ℝ⁷`, and the operator on such fields is `∑ₗ A(vₗ) ∂ₗ` with
`A(v) = ∑ⱼ vʲ Aⱼ`. By polarisation it is again of Dirac type, so `dirac_liouville`
(`GenericLiouville.lean`) applies.

Case (v) of the models assumption (bounded `d`): the field is a constant `c`; if the field is equivariant
under a group acting linearly on the values, `c` is fixed by that action. For `𝔻̂` the vector part
of `c` is then fixed by `λ(Γ_∞)`, hence `0` by hypothesis; for `𝒟_𝖳`, `c ∈ K₀`. These are
immediate from `flat_liouville` (`flat_liouville_const_fixed`).

Proved (no lemmas left): `DiracTable.polarize`, `DiracTable.factor_laplacian`, `dTTable`, `dhatTable`, `DiracTable.flat_liouville`,
`flat_liouville_const_fixed`.
-/

open Metric Set

namespace EinsteinSmallDiameter
namespace Existence

open G2

/-- A rational constant-coefficient Dirac system on `ℝ⁷` with `N` unknowns and `R` equations. -/
structure DiracTable (N R : ℕ) where
  /-- Coefficient of `∂ⱼ` (an `R × N` matrix). -/
  A : Fin 7 → Fin R → Fin N → ℚ
  /-- The left factor (an `N × R` matrix per direction). -/
  K : Fin 7 → Fin N → Fin R → ℚ
  /-- `KᵢAⱼ + KⱼAᵢ = 2δᵢⱼ Id`. -/
  anticomm : ∀ i j a b, ∑ m, (K i a m * A j m b + K j a m * A i m b) =
    2 * ((dl i j : ℚ) * (if a = b then 1 else 0))

/-- The table of `𝒟_𝖳` (Route A, `𝖳 = 1 - (7/9)π₁`). -/
def dTTable : DiracTable 35 63 where
  A := dTSymbol
  K := dTFactor
  anticomm i j a b := by
    rw [dT_dirac_factor]
    simp [dl35]

/-- The table of the multiplier operator `𝔻̂`. -/
def dhatTable : DiracTable 8 8 where
  A := fun j m n => (dhatSymbol j m n : ℚ)
  K := dhatFactor
  anticomm i j a b := by
    rw [dhat_dirac_factor]
    simp [dl8]

namespace DiracTable

variable {N R : ℕ} (T : DiracTable N R)

/-- `A(v) = ∑ⱼ vʲ Aⱼ` as a continuous linear map `ℝᴺ → ℝᴿ`. -/
noncomputable def opA (v : Fin 7 → ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin R) :=
  (Matrix.toEuclideanLin (Matrix.of fun m b => ∑ j, v j * (T.A j m b : ℝ))).toContinuousLinearMap

/-- `K(v) = ∑ᵢ vⁱ Kᵢ` as a continuous linear map `ℝᴿ → ℝᴺ`. -/
noncomputable def opK (v : Fin 7 → ℝ) : EuclideanSpace ℝ (Fin R) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin (Matrix.of fun a m => ∑ i, v i * (T.K i a m : ℝ))).toContinuousLinearMap

/-- **Lemma (polarisation).** `K(v)A(w) + K(w)A(v) = 2⟨v,w⟩ Id`.
Proof: `ContinuousLinearMap.ext`, then on `EuclideanSpace.single b 1` reduce to matrix entries
(`Matrix.toEuclideanLin_apply`, `Matrix.mulVec`, `EuclideanSpace.single`); expand
`∑_m (∑ᵢ vⁱKᵢ)(∑ⱼ wʲAⱼ) + (v ↔ w)` as `∑ᵢⱼ vⁱwʲ ∑ₘ (KᵢAⱼ + KⱼAᵢ)` (exchange of finite sums,
`Finset.sum_comm`, `Finset.mul_sum`), apply `T.anticomm` cast to `ℝ` (`exact_mod_cast`) and
`Finset.sum_ite_eq`. -/
theorem polarize (v w : Fin 7 → ℝ) :
    (T.opK v).comp (T.opA w) + (T.opK w).comp (T.opA v) =
      (2 * ∑ j, v j * w j) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  have key : ∀ i j a b, ∑ m, ((T.K i a m : ℝ) * (T.A j m b : ℝ) + (T.K j a m : ℝ) * (T.A i m b : ℝ))
      = 2 * ((dl i j : ℝ) * (if a = b then 1 else 0)) := by
    intro i j a b
    have h := congrArg (fun q : ℚ => (q : ℝ)) (T.anticomm i j a b)
    simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat] at h
    rw [h]; split_ifs <;> simp
  have hM : (Matrix.of fun a m => ∑ i, v i * (T.K i a m : ℝ)) * (Matrix.of fun m b => ∑ j, w j * (T.A j m b : ℝ))
      + (Matrix.of fun a m => ∑ i, w i * (T.K i a m : ℝ)) * (Matrix.of fun m b => ∑ j, v j * (T.A j m b : ℝ))
      = (2 * ∑ j, v j * w j) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have e1 : ∑ m, (∑ i, v i * (T.K i a m : ℝ)) * (∑ j, w j * (T.A j m b : ℝ))
        = ∑ i, ∑ j, v i * w j * ∑ m, (T.K i a m : ℝ) * (T.A j m b : ℝ) := by
      calc ∑ m, (∑ i, v i * (T.K i a m : ℝ)) * (∑ j, w j * (T.A j m b : ℝ))
          = ∑ m, ∑ i, ∑ j, (v i * (T.K i a m : ℝ)) * (w j * (T.A j m b : ℝ)) := by
            simp only [Finset.sum_mul_sum]
        _ = ∑ i, ∑ m, ∑ j, (v i * (T.K i a m : ℝ)) * (w j * (T.A j m b : ℝ)) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ m, (v i * (T.K i a m : ℝ)) * (w j * (T.A j m b : ℝ)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    have e2 : ∑ m, (∑ i, w i * (T.K i a m : ℝ)) * (∑ j, v j * (T.A j m b : ℝ))
        = ∑ i, ∑ j, v i * w j * ∑ m, (T.K j a m : ℝ) * (T.A i m b : ℝ) := by
      calc ∑ m, (∑ i, w i * (T.K i a m : ℝ)) * (∑ j, v j * (T.A j m b : ℝ))
          = ∑ m, ∑ i, ∑ j, (w i * (T.K i a m : ℝ)) * (v j * (T.A j m b : ℝ)) := by
            simp only [Finset.sum_mul_sum]
        _ = ∑ i, ∑ m, ∑ j, (w i * (T.K i a m : ℝ)) * (v j * (T.A j m b : ℝ)) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ m, (w i * (T.K i a m : ℝ)) * (v j * (T.A j m b : ℝ)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ m, (w i * (T.K i a m : ℝ)) * (v j * (T.A j m b : ℝ)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [e1, e2, ← Finset.sum_add_distrib]
    have e3 : ∀ i, ∑ j, v i * w j * ∑ m, (T.K i a m : ℝ) * (T.A j m b : ℝ)
        + ∑ j, v i * w j * ∑ m, (T.K j a m : ℝ) * (T.A i m b : ℝ)
        = 2 * (v i * w i) * (if a = b then 1 else 0) := by
      intro i
      rw [← Finset.sum_add_distrib]
      have : ∀ j, v i * w j * ∑ m, (T.K i a m : ℝ) * (T.A j m b : ℝ)
          + v i * w j * ∑ m, (T.K j a m : ℝ) * (T.A i m b : ℝ)
          = v i * w j * (2 * ((dl i j : ℝ) * (if a = b then 1 else 0))) := by
        intro j
        rw [← mul_add, ← Finset.sum_add_distrib, key]
      simp only [this]
      rw [Finset.sum_eq_single i]
      · simp [dl] <;> ring
      · intro j _ hj; simp [dl, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [e3]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  ext x : 1
  simp only [opK, opA, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  ext a
  have hx := congrFun (congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => Matrix.mulVec M x.ofLp) hM) a
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply] at hx
  simpa using hx

/-- **Flat Liouville proposition for a Dirac table (from `polarize` and `dirac_liouville`).**
Let `v : Fin n → ℝ⁷` be orthonormal (the non-collapsed directions in a `G₂`-frame), `𝓕` a family
of affine subspaces of `ℝⁿ` of codimension `≥ 2`, at most `N₀` meeting each unit ball, `L` their
union, `-1 < δ < 0`. If `u : ℝⁿ → ℝᴺ` is `C¹` off `L`, solves `∑ₗ A(vₗ)∂ₗu = 0` there and
`|u| ≤ C d^δ` (`d = dist(·,L)`), then `u` is constant off `L`, and `0` if `d` is unbounded. -/
theorem flat_liouville {n : ℕ} (v : Fin n → Fin 7 → ℝ)
    (hv : ∀ l l', ∑ j, v l j * v l' j = if l = l' then 1 else 0)
    (𝓕 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
    (hcodim : ∀ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      Module.finrank ℝ S.direction + 2 ≤ n)
    (N₀ : ℕ) (hfin : ∀ x : EuclideanSpace ℝ (Fin n),
      {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀)
    {δ C : ℝ} (hδ : -1 < δ) (hδ0 : δ < 0) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hu : ContDiffOn ℝ 1 u (⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))))ᶜ)
    (heq : ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))),
      ∑ l, T.opA (v l) (fderiv ℝ u x (EuclideanSpace.single l 1)) = 0)
    (hbound : ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))),
      ‖u x‖ ≤ C * infDist x (⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n)))) ^ δ) :
    (∃ c, ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))), u x = c) ∧
      (¬ BddAbove (range fun x => infDist x (⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))), u x = 0) := by
  refine dirac_liouville (fun l => T.opA (v l)) (fun l => T.opK (v l)) (fun l l' => ?_) 𝓕 hcodim
    N₀ hfin hδ hδ0 u hu heq hbound
  rw [T.polarize, hv]
  split_ifs <;> simp

/-- Orthonormality of the standard basis vectors of `ℝ⁷` (as functions). -/
theorem single_dot (i j : Fin 7) :
    ∑ k, (Pi.single i (1:ℝ) : Fin 7 → ℝ) k * (Pi.single j (1:ℝ) : Fin 7 → ℝ) k
      = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [Pi.single_apply]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hk : k = i <;> simp [Pi.single_apply, hk, h]

/-- Algebraic core of `factor_laplacian`: for a symmetric array `D i j` of vectors,
`∑ᵢⱼ K(eᵢ)A(eⱼ) D i j = ∑ᵢ D i i`. -/
theorem factor_laplacian_alg (D : Fin 7 → Fin 7 → EuclideanSpace ℝ (Fin N))
    (hs : ∀ i j, D i j = D j i) :
    ∑ i, T.opK (Pi.single i 1) (∑ j, T.opA (Pi.single j 1) (D i j)) = ∑ i, D i i := by
  obtain ⟨P, hP⟩ : ∃ P : Fin 7 → Fin 7 → EuclideanSpace ℝ (Fin N),
      ∀ i j, P i j = T.opK (Pi.single i 1) (T.opA (Pi.single j 1) (D i j)) := ⟨_, fun _ _ => rfl⟩
  have hS : ∑ i, T.opK (Pi.single i 1) (∑ j, T.opA (Pi.single j 1) (D i j)) = ∑ i, ∑ j, P i j := by
    simp only [hP, map_sum]
  have hpol : ∀ i j, P i j + P j i = (2 * (if i = j then (1:ℝ) else 0)) • D i j := by
    intro i j
    have := congrArg (fun L => L (D i j)) (T.polarize (Pi.single i 1) (Pi.single j 1))
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, single_dot i j] at this
    rw [hP, hP, hs j i]; exact this
  have h1 : ∑ i, ∑ j, P i j = ∑ i, ∑ j, P j i := Finset.sum_comm
  have h2 : (∑ i, ∑ j, P i j) + (∑ i, ∑ j, P i j)
      = ∑ i, ∑ j, (2 * (if i = j then (1:ℝ) else 0)) • D i j := by
    calc (∑ i, ∑ j, P i j) + (∑ i, ∑ j, P i j) = (∑ i, ∑ j, P i j) + ∑ i, ∑ j, P j i := by
          rw [← h1]
      _ = ∑ i, ∑ j, (P i j + P j i) := by simp only [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpol i j
  have h3 : ∑ i, ∑ j, (2 * (if i = j then (1:ℝ) else 0)) • D i j = ∑ i, (2:ℝ) • D i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hS]
  have h4 : (2:ℝ) • (∑ i, ∑ j, P i j) = (2:ℝ) • ∑ i, D i i := by
    rw [two_smul, h2, h3, ← Finset.smul_sum]
  exact smul_right_injective _ (two_ne_zero) h4

/-- **Lemma (`𝒦𝒜 = Δ` componentwise, constant coefficients).** For a `C²` map
`u : ℝ⁷ → ℝᴺ`, with `𝒜u = ∑ⱼ A(eⱼ)∂ⱼu` and `𝒦w = ∑ᵢ K(eᵢ)∂ᵢw`: `𝒦(𝒜u) = ∑ᵢ ∂ᵢ²u`.
Proof: linearity of the constant maps (`ContinuousLinearMap.fderiv`, `fderiv_sum`), so
`𝒦𝒜u = ∑ᵢⱼ K(eᵢ)A(eⱼ)∂ᵢ∂ⱼu`; symmetrise with `second_derivative_symmetric`
(`ContDiffAt.isSymmSndFDerivAt`) and apply `polarize` with `v = eᵢ, w = eⱼ`. -/
theorem factor_laplacian (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin N))
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin 7)) :
    ∑ i, T.opK (Pi.single i 1) (fderiv ℝ (fun y => ∑ j, T.opA (Pi.single j 1)
        (fderiv ℝ u y (EuclideanSpace.single j 1))) x (EuclideanSpace.single i 1)) =
      ∑ i, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hj : ∀ j : Fin 7, HasFDerivAt (fun y => T.opA (Pi.single j 1) (fderiv ℝ u y (EuclideanSpace.single j 1)))
      ((T.opA (Pi.single j 1)).comp ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single j (1:ℝ))).comp (fderiv ℝ (fderiv ℝ u) x))) x := fun j =>
    (T.opA _).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single j (1:ℝ))).hasFDerivAt.comp x (hd x).hasFDerivAt)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j)
  rw [hs.fderiv]
  have symm := hu.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, map_sum, iteratedFDeriv_two_apply]
  simpa only [map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using T.factor_laplacian_alg (fun i j => fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)) (fun i j => symm _ _)

end DiracTable

/-- **Case (v), equivariance.** If a field `u` on `ℝⁿ ∖ L` is constant `= c`, and is
equivariant, `u (γ x) = ρ u x`, for some map `γ` of the base preserving the complement of `L` and
some map `ρ` of the values, then `ρ c = c`. Applied with `ρ = λ(γ)` acting on `Λ³` (resp. on
vectors): the constant lies in `K₀` (resp. is a fixed vector, hence `0` by the models assumption, (v)). -/
theorem flat_liouville_const_fixed {X V : Type*} (L : Set X) (u : X → V) (c : V)
    (hc : ∀ x ∉ L, u x = c) (γ : X → X) (hγ : ∀ x ∉ L, γ x ∉ L) (ρ : V → V)
    (hu : ∀ x ∉ L, u (γ x) = ρ (u x)) (x₀ : X) (hx₀ : x₀ ∉ L) : ρ c = c := by
  calc ρ c = ρ (u x₀) := by rw [hc x₀ hx₀]
    _ = u (γ x₀) := (hu x₀ hx₀).symm
    _ = c := hc _ (hγ x₀ hx₀)

end Existence
end EinsteinSmallDiameter
