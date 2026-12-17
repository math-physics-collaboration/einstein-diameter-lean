import EinsteinSmallDiameter.NearlyParallel.AlgebraDefs
import EinsteinSmallDiameter.NearlyParallel.AlgebraP1B
import EinsteinSmallDiameter.NearlyParallel.AlgebraP2
import EinsteinSmallDiameter.G2.StandardCoeff
import EinsteinSmallDiameter.G2.StandardCoeffIdentities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Pointwise algebra for L1 (nearly parallel G₂ ⇒ Einstein), in coordinates

Everything here is finite linear algebra on real arrays indexed by `Fin 7`, with the integer
tables `G2.phiC`, `G2.psiC` of the standard forms `φ₀`, `ψ₀ = ⋆φ₀` (`StandardCoeff.lean`;
`vol = -e⁰¹²³⁴⁵⁶`). No manifolds. The geometric files turn tensors at a point into
such arrays by evaluating them on a G₂ frame.

Conventions: `phiR i j k = φ₀(e_i, e_j, e_k)`, `psiR i j k l = ψ₀(e_i, …, e_l)`, `dl` = Kronecker,
`W m a b c d = (e^m ∧ φ₀)(e_a, e_b, e_c, e_d)`.

**Cost rule**: no `decide` over more than a few thousand
cases; split table identities per outer index (generate the lemmas by script), or expand sums
with `Fin.sum_univ_succ` and close with `norm_num`/`linear_combination`.

Lemmas (all pointwise algebra): `psi_psi_contract`, `phi_phi_contract1`, `phi_phi_contract2`,
`phi_psi_contract_eq_neg_W`, `eq_iota_psi_of_linT1` (P1), `torsion_eq_smul_id` (P2),
`g2_contract_of_derivation` (P3a), `ricci_eq_zero_of_g2` (P3b).
-/

namespace EinsteinSmallDiameter
namespace NearlyParallel
namespace Alg

open G2

/-- (t1, real form) `∑_{k,l} φ_{ikl} φ_{jkl} = 6 δ_{ij}` (cast of the integer
identity `G2.t1`; or prove per `i`). -/
theorem phi_phi_contract1 (i j : Fin 7) :
    ∑ k, ∑ l, phiR i k l * phiR j k l = 6 * dl i j := by
  have h := G2.phiC_contract_two i j
  have h' : ((∑ k, ∑ l, phiC i k l * phiC j k l : ℤ) : ℝ) = ((6 * G2.dl i j : ℤ) : ℝ) := by rw [h]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at h'
  simp only [phiR, Alg.dl, G2.dl] at *
  rw [h']; split_ifs <;> simp

/-- (t2, real form) `∑_l φ_{ijl} φ_{abl} = δ_{ia}δ_{jb} - δ_{ib}δ_{ja} + ψ_{ijab}` (cast of
`G2.t2`; prove per `(i, j)` to respect the cost rule). -/
theorem phi_phi_contract2 (i j a b : Fin 7) :
    ∑ l, phiR i j l * phiR a b l = dl i a * dl j b - dl i b * dl j a + psiR i j a b := by
  have h := G2.phiC_phiC i j a b
  have h' : ((∑ l, phiC i j l * phiC a b l : ℤ) : ℝ) = ((G2.dl i a * G2.dl j b - G2.dl i b * G2.dl j a + psiC i j a b : ℤ) : ℝ) := by rw [h]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub] at h'
  simp only [phiR, psiR, Alg.dl, G2.dl] at *
  rw [h']; split_ifs <;> simp

/-- (t5) `∑_{j,k,l} ψ_{mjkl} ψ_{njkl} = 24 δ_{mn}`. -/
theorem psi_psi_contract (m n : Fin 7) :
    ∑ j, ∑ k, ∑ l, psiR m j k l * psiR n j k l = 24 * dl m n := by
  have h := G2.psiC_contract_three m n
  have h' : ((∑ j, ∑ k, ∑ l, psiC m j k l * psiC n j k l : ℤ) : ℝ) = ((24 * G2.dl m n : ℤ) : ℝ) := by rw [h]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at h'
  simp only [psiR, Alg.dl, G2.dl] at *
  rw [h']; split_ifs <;> simp

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_0 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 0 a b l * phiC c d l + phiC a b l * psiC 0 c d l)
   = -(G2.dl 0 a * phiC b c d - G2.dl 0 b * phiC a c d + G2.dl 0 c * phiC a b d - G2.dl 0 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_1 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 1 a b l * phiC c d l + phiC a b l * psiC 1 c d l)
   = -(G2.dl 1 a * phiC b c d - G2.dl 1 b * phiC a c d + G2.dl 1 c * phiC a b d - G2.dl 1 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_2 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 2 a b l * phiC c d l + phiC a b l * psiC 2 c d l)
   = -(G2.dl 2 a * phiC b c d - G2.dl 2 b * phiC a c d + G2.dl 2 c * phiC a b d - G2.dl 2 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_3 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 3 a b l * phiC c d l + phiC a b l * psiC 3 c d l)
   = -(G2.dl 3 a * phiC b c d - G2.dl 3 b * phiC a c d + G2.dl 3 c * phiC a b d - G2.dl 3 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_4 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 4 a b l * phiC c d l + phiC a b l * psiC 4 c d l)
   = -(G2.dl 4 a * phiC b c d - G2.dl 4 b * phiC a c d + G2.dl 4 c * phiC a b d - G2.dl 4 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_5 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 5 a b l * phiC c d l + phiC a b l * psiC 5 c d l)
   = -(G2.dl 5 a * phiC b c d - G2.dl 5 b * phiC a c d + G2.dl 5 c * phiC a b d - G2.dl 5 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6_6 : ∀ a b c d : Fin 7, sum7 (fun l => psiC 6 a b l * phiC c d l + phiC a b l * psiC 6 c d l)
   = -(G2.dl 6 a * phiC b c d - G2.dl 6 b * phiC a c d + G2.dl 6 c * phiC a b d - G2.dl 6 d * phiC a b c) := by decide +kernel

/-- Helper lemma for the proof of the neighbouring statement (finite check, reindexing or expanded identity). -/
theorem aux_t6 : ∀ m a b c d : Fin 7, sum7 (fun l => psiC m a b l * phiC c d l + phiC a b l * psiC m c d l)
   = -(G2.dl m a * phiC b c d - G2.dl m b * phiC a c d + G2.dl m c * phiC a b d - G2.dl m d * phiC a b c) := by
  intro m
  match m with
  | 0 => exact aux_t6_0
  | 1 => exact aux_t6_1
  | 2 => exact aux_t6_2
  | 3 => exact aux_t6_3
  | 4 => exact aux_t6_4
  | 5 => exact aux_t6_5
  | 6 => exact aux_t6_6

/-- (t6) `∑_l (ψ_{mabl} φ_{cdl} + φ_{abl} ψ_{mcdl}) = -(e^m ∧ φ₀)_{abcd}`: the infinitesimal
action of `ι_{e_m}ψ₀` (as a variation of `φ`) on the identity t2. Integer table
identity over `7⁵` index values: split into one lemma per `(m, a)` (49 lemmas of 343 cases) or
expand. -/
theorem phi_psi_contract_eq_neg_W (m a b c d : Fin 7) :
    ∑ l, (psiR m a b l * phiR c d l + phiR a b l * psiR m c d l) = -W m a b c d := by
  have h : ((∑ l, (psiC m a b l * phiC c d l + phiC a b l * psiC m c d l) : ℤ) : ℝ)
      = ((-(G2.dl m a * phiC b c d - G2.dl m b * phiC a c d + G2.dl m c * phiC a b d - G2.dl m d * phiC a b c) : ℤ) : ℝ) := by
    congr 1
    rw [Fin.sum_univ_seven]
    exact aux_t6 m a b c d
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg] at h
  simp only [phiR, psiR, W, Alg.dl, G2.dl] at *
  rw [h]; split_ifs <;> simp

/-- **P1 (`∇φ` lies in `Λ³₇`).** A totally antisymmetric `ξ` satisfying the linearisation of
t1, `∑_{k,l} (ξ_{akl} φ_{ckl} + φ_{akl} ξ_{ckl}) = 0` for all `a, c`, is `ι_w ψ₀` with
`w_m = (1/24) ∑ ξ_{pqr} ψ_{mpqr}`.

Proof idea: the kernel of the linearised map on `Λ³` (35-dim) is the 7-dim `{ι_w ψ₀}` (rank 28).
Write each of the 35 independent conclusions `ξ_{ijk} - (ι_wψ₀)_{ijk} = 0` (`i<j<k`)
as an explicit rational linear combination of the hypotheses (find the coefficients with a
script), reduce all sums by `Fin.sum_univ_succ`/`simp [phiR, psiR, phiC, psiC]`, close with
`linear_combination`; antisymmetry reduces general `(i,j,k)` to `i<j<k`. -/
theorem eq_iota_psi_of_linT1 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) (i j k : Fin 7) :
    ξ i j k = ∑ m, ((1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r) * psiR m i j k := by
  exact eq_iota_psi_of_linT1_core ξ h12 h23 hlin i j k

/-- **P2 (the intrinsic torsion is a multiple of the identity).** Let `T` be a `7×7` matrix,
`ξ_a := ι_{T e_a} ψ₀` (`ξ a i j k = ∑ₘ T a m ψ_{mijk}`) and `η_a := -(T e_a)♭ ∧ φ₀`
(`η a i j k l = -∑ₘ T a m W m i j k l`). If the alternations satisfy
`alt ξ = τ ψ₀` (this is `dφ = τ ψ`) and `alt η = 0` (this is `dψ = 0`), then `T = (τ/4) Id`.

Proof idea: the linear map `T ↦ (alt ξ, alt η)` is injective (rank 49; `alt ξ` alone has
rank 35 only) and sends `Id` to `(4ψ₀, 0)`. Apply the hypotheses to `T - (τ/4) Id` or exhibit
each `T a m - (τ/4) δ_{am}` as a linear combination of hypothesis instances (script). -/
theorem torsion_eq_smul_id (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (a m : Fin 7) : T a m = τ / 4 * dl a m := by
  exact torsion_eq_smul_id_core T τ hφ hψ a m

/-- **P3a (`g₂` as a kernel).** A skew matrix `A` (`A m a = ⟨A e_a, e_m⟩`) which annihilates
`φ₀` as a derivation, `φ(Ae_a, e_b, e_c) + φ(e_a, Ae_b, e_c) + φ(e_a, e_b, Ae_c) = 0`, satisfies
`∑_{k,l} A_{kl} φ_{klm} = 0` for every `m`.

Proof idea: contract the hypothesis with `φ_{dbc}` and use t1, t2: one gets
`4 A_{da} + 2 ∑ A_{mb} ψ_{amdb} = 0`; contract again with `φ`, or simply solve the 7 conclusions
as linear combinations of the 35 + 21 hypothesis instances (script). -/
theorem g2_contract_of_derivation (A : Fin 7 → Fin 7 → ℝ) (hskew : ∀ i j, A j i = -A i j)
    (hder : ∀ a b c : Fin 7,
      ∑ m, (A m a * phiR m b c + A m b * phiR a m c + A m c * phiR a b m) = 0) (m : Fin 7) :
    ∑ k, ∑ l, A k l * phiR k l m = 0 := by
  match m with
  | 0 =>
    have hder_1_2_5 := hder 1 2 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_2_5
    have hder_1_3_4 := hder 1 3 4
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_3_4
    have hder_2_3_6 := hder 2 3 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_2_3_6
    have hder_4_5_6 := hder 4 5 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_4_5_6
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_1_2_5, hder_1_3_4, hder_2_3_6, hder_4_5_6]
  | 1 =>
    have hder_0_2_5 := hder 0 2 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_2_5
    have hder_0_3_4 := hder 0 3 4
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_3_4
    have hder_2_4_6 := hder 2 4 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_2_4_6
    have hder_3_5_6 := hder 3 5 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_3_5_6
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_0_2_5, hder_0_3_4, hder_2_4_6, hder_3_5_6]
  | 2 =>
    have hder_0_1_5 := hder 0 1 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_1_5
    have hder_0_3_6 := hder 0 3 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_3_6
    have hder_1_4_6 := hder 1 4 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_4_6
    have hder_3_4_5 := hder 3 4 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_3_4_5
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_0_1_5, hder_0_3_6, hder_1_4_6, hder_3_4_5]
  | 3 =>
    have hder_0_1_4 := hder 0 1 4
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_1_4
    have hder_0_2_6 := hder 0 2 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_2_6
    have hder_1_5_6 := hder 1 5 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_5_6
    have hder_2_4_5 := hder 2 4 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_2_4_5
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_0_1_4, hder_0_2_6, hder_1_5_6, hder_2_4_5]
  | 4 =>
    have hder_0_1_3 := hder 0 1 3
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_1_3
    have hder_0_5_6 := hder 0 5 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_5_6
    have hder_1_2_6 := hder 1 2 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_2_6
    have hder_2_3_5 := hder 2 3 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_2_3_5
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_0_1_3, hder_0_5_6, hder_1_2_6, hder_2_3_5]
  | 5 =>
    have hder_0_1_2 := hder 0 1 2
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_1_2
    have hder_0_4_6 := hder 0 4 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_4_6
    have hder_1_3_6 := hder 1 3 6
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_3_6
    have hder_2_3_4 := hder 2 3 4
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_2_3_4
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_0_1_2, hder_0_4_6, hder_1_3_6, hder_2_3_4]
  | 6 =>
    have hder_0_2_3 := hder 0 2 3
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_2_3
    have hder_0_4_5 := hder 0 4 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_0_4_5
    have hder_1_2_4 := hder 1 2 4
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_2_4
    have hder_1_3_5 := hder 1 3 5
    simp [Fin.sum_univ_seven, phiR, phiC] at hder_1_3_5
    simp [Fin.sum_univ_seven, phiR, phiC]
    linarith [hder_0_2_3, hder_0_4_5, hder_1_2_4, hder_1_3_5]

/-- `φ_{abc}` is invariant under cyclic permutation. -/
theorem phiR_cyc (a b c : Fin 7) : phiR a b c = phiR c a b := by
  have h : ∀ a b c : Fin 7, phiC a b c = phiC c a b := by decide +kernel
  simp only [phiR, h a b c]

/-- `ψ_{pjkl}` is invariant under cyclic permutation of the last three indices. -/
theorem psiR_cyc3 (p j k l : Fin 7) : psiR p k l j = psiR p j k l := by
  have h : ∀ p j k l : Fin 7, psiC p k l j = psiC p j k l := by decide +kernel
  simp only [psiR, h p j k l]

/-- Cyclic relabelling of a triple sum over `Fin 7`. -/
theorem cyc_sum (g : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ j, ∑ k, ∑ l, g j k l = ∑ j, ∑ k, ∑ l, g k l j :=
  (Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm)).symm

/-- **P3b (a `g₂`-valued algebraic curvature tensor is Ricci-flat).** If `R` has the
symmetries of a Riemann tensor (`R i j k l = Rm(e_i,e_j,e_k,e_l)`) and every `R(e_i,e_j)` lies in
`g₂` (`∑_{k,l} R_{ijkl} φ_{klm} = 0`), then its Ricci contraction `∑ᵢ R_{ijpi}` vanishes.

Proof idea (index proof): contract the hypothesis with `φ_{jmp}` and sum over
`j, m`; by t2 the `δδ` terms give `-2 ∑_j R_{ijjp}` and the `ψ` term is
`∑_{jkl} R_{ijkl} ψ_{jklp}`, which vanishes by the Bianchi identity (in the last three indices,
from `hb` and `hpair`) since `ψ` is totally antisymmetric; finish with pair symmetry. Work with
`Finset.sum_comm`, `Finset.mul_sum`, `phi_phi_contract2`; avoid expanding all `7⁴` terms. -/
theorem ricci_eq_zero_of_g2 (R : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (h1 : ∀ i j k l, R j i k l = -R i j k l) (h2 : ∀ i j k l, R i j l k = -R i j k l)
    (hpair : ∀ i j k l, R k l i j = R i j k l)
    (hb : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hg2 : ∀ i j m, ∑ k, ∑ l, R i j k l * phiR k l m = 0) (j p : Fin 7) :
    ∑ i, R i j p i = 0 := by
  -- first Bianchi identity in the last three indices
  have BL : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0 := by
    intro i j k l
    linarith [hb j k l i, hpair j k l i, h1 i l j k, hpair j i k l, h1 i j k l, hpair k i l j,
      h1 i k l j]
  have key : ∀ i p, ∑ j, R i j j p = 0 := by
    intro i p
    -- the Bianchi term vanishes
    have Q0 : ∑ j, ∑ k, ∑ l, R i j k l * psiR p j k l = 0 := by
      set f : Fin 7 → Fin 7 → Fin 7 → ℝ := fun j k l => R i j k l * psiR p j k l with hf
      have e1 : ∑ j, ∑ k, ∑ l, f j k l = ∑ j, ∑ k, ∑ l, f k l j := cyc_sum f
      have e2 : ∑ j, ∑ k, ∑ l, f k l j = ∑ j, ∑ k, ∑ l, f l j k :=
        cyc_sum (fun j k l => f k l j)
      have e3 : ∑ j, ∑ k, ∑ l, (f j k l + f k l j + f l j k) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro l _
        simp only [hf]
        have c1 : psiR p k l j = psiR p j k l := psiR_cyc3 p j k l
        have c2 : psiR p l j k = psiR p j k l := by
          exact (psiR_cyc3 p k l j).trans c1
        rw [c1, c2]
        have := BL i j k l
        linear_combination (psiR p j k l) * this
      simp only [Finset.sum_add_distrib] at e3
      have : ∑ j, ∑ k, ∑ l, f j k l = 0 := by linarith
      simpa [hf] using this
    -- contract `hg2` with `φ_{jmp}`
    have S : ∑ j, ∑ m, phiR j m p * (∑ k, ∑ l, R i j k l * phiR k l m) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro m _
      rw [hg2 i j m, mul_zero]
    have S2 : ∑ j, ∑ m, phiR j m p * (∑ k, ∑ l, R i j k l * phiR k l m)
        = ∑ j, ∑ k, ∑ l, R i j k l * (∑ m, phiR p j m * phiR k l m) := by
      calc ∑ j, ∑ m, phiR j m p * (∑ k, ∑ l, R i j k l * phiR k l m)
          = ∑ j, ∑ m, ∑ k, ∑ l, R i j k l * (phiR p j m * phiR k l m) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [phiR_cyc j m p]; ring
        _ = ∑ j, ∑ k, ∑ m, ∑ l, R i j k l * (phiR p j m * phiR k l m) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ l, ∑ m, R i j k l * (phiR p j m * phiR k l m) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ l, R i j k l * (∑ m, phiR p j m * phiR k l m) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
    have S3 : ∑ j, ∑ k, ∑ l, R i j k l * (∑ m, phiR p j m * phiR k l m)
        = ∑ j, ∑ k, ∑ l, (R i j k l * (dl p k * dl j l - dl p l * dl j k)
            + R i j k l * psiR p j k l) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      rw [phi_phi_contract2]; ring
    simp only [Finset.sum_add_distrib] at S3
    rw [Q0] at S3
    have T1 : ∑ j, ∑ k, ∑ l, R i j k l * (dl p k * dl j l - dl p l * dl j k)
        = ∑ j, R i j p j - ∑ j, R i j j p := by
      simp only [mul_sub, Finset.sum_sub_distrib, dl]
      simp [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
    have T2 : ∑ j, R i j p j = - ∑ j, R i j j p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => h2 i j j p
    linarith
  calc ∑ i, R i j p i = ∑ i, R p i i j := Finset.sum_congr rfl fun i _ => (hpair i j p i).symm
    _ = 0 := key p j

end Alg
end NearlyParallel
end EinsteinSmallDiameter
