import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise algebra for Hitchin's lemma (`ricciFlat`), in the adapted frame `(f, I₀f, I₁f, I₂f)`

* `torsion_zero`: `∇W_i = 0` from closedness plus the differentiated quaternion relations
  (a finite linear system of rank 72, certificate found by exact elimination).
* `ricci_zero`: an algebraic curvature tensor whose `R(u,v)` kills the three forms has zero
  Ricci contraction (certificate: exact elimination, rank 16 of 21).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace EinsteinSmallDiameter.Existence.CoreRicciFlatAux

/-- The standard matrices `g(I_i f_a, f_b)` of the quaternionic triple in the adapted frame
`(f, I₀ f, I₁ f, I₂ f)`. -/
def Jstd : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0,1,0,0],![-1,0,0,0],![0,0,0,-1],![0,0,1,0]],
    ![![0,0,1,0],![0,0,0,1],![-1,0,0,0],![0,-1,0,0]],
    ![![0,0,0,1],![0,0,-1,0],![0,1,0,0],![-1,0,0,0]]]

/-- Structure constants: `Jstd i * Jstd j = -δ_ij + ∑ₖ Cst i j k • Jstd k`. -/
def Cst : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0,0,0],![0,0,1],![0,-1,0]],
    ![![0,0,-1],![0,0,0],![1,0,0]],
    ![![0,1,0],![-1,0,0],![0,0,0]]]

/-- **`∇W_i = 0` from `dW_i = 0`** (pointwise algebra). `T i a b c = (∇_a W_i)(f_b, f_c)` in the adapted
frame; `h1` is `dW_i = 0`, `h2` the derivative of `W_i W_j = -δ_ij + C_ijk W_k`. -/
theorem torsion_zero (T : Fin 3 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ i a b c, T i a b c = -T i a c b)
    (h1 : ∀ i a b c, T i a b c + T i b c a + T i c a b = 0)
    (h2 : ∀ i j w u v, ∑ a, (T i w u a * Jstd j a v + Jstd i u a * T j w a v) =
      ∑ k, Cst i j k * T k w u v) :
    ∀ i a b c, T i a b c = 0 := by
  have td : ∀ i a b, T i a b b = 0 := fun i a b => by have := hT i a b b; linarith
  have t10 : ∀ i a, T i a 1 0 = -T i a 0 1 := fun i a => hT i a 1 0
  have t20 : ∀ i a, T i a 2 0 = -T i a 0 2 := fun i a => hT i a 2 0
  have t30 : ∀ i a, T i a 3 0 = -T i a 0 3 := fun i a => hT i a 3 0
  have t21 : ∀ i a, T i a 2 1 = -T i a 1 2 := fun i a => hT i a 2 1
  have t31 : ∀ i a, T i a 3 1 = -T i a 1 3 := fun i a => hT i a 3 1
  have t32 : ∀ i a, T i a 3 2 = -T i a 2 3 := fun i a => hT i a 3 2
  have r0 := h1 0 0 1 2
  have r1 := h1 0 0 1 3
  have r2 := h1 0 0 2 3
  have r3 := h1 0 1 2 3
  have r4 := h1 1 0 1 2
  have r5 := h1 1 0 1 3
  have r6 := h1 1 0 2 3
  have r7 := h1 1 1 2 3
  have r8 := h1 2 0 1 2
  have r9 := h1 2 0 1 3
  have r10 := h1 2 0 2 3
  have r11 := h1 2 1 2 3
  have r12 := h2 0 0 0 0 0
  have r13 := h2 0 0 0 0 2
  have r14 := h2 0 0 0 0 3
  have r15 := h2 0 0 0 2 2
  have r16 := h2 0 0 1 0 0
  have r17 := h2 0 0 1 0 2
  have r18 := h2 0 0 1 0 3
  have r19 := h2 0 0 1 2 2
  have r20 := h2 0 0 2 0 0
  have r21 := h2 0 0 2 0 2
  have r22 := h2 0 0 2 0 3
  have r23 := h2 0 0 2 2 2
  have r24 := h2 0 0 3 0 0
  have r25 := h2 0 0 3 0 2
  have r26 := h2 0 0 3 0 3
  have r27 := h2 0 0 3 2 2
  have r28 := h2 0 1 0 0 0
  have r29 := h2 0 1 0 0 1
  have r30 := h2 0 1 0 0 2
  have r31 := h2 0 1 0 0 3
  have r32 := h2 0 1 0 1 2
  have r33 := h2 0 1 0 1 3
  have r34 := h2 0 1 0 2 0
  have r35 := h2 0 1 0 2 1
  have r36 := h2 0 1 0 2 2
  have r37 := h2 0 1 0 2 3
  have r38 := h2 0 1 1 0 0
  have r39 := h2 0 1 1 0 1
  have r40 := h2 0 1 1 0 2
  have r41 := h2 0 1 1 0 3
  have r42 := h2 0 1 1 1 2
  have r43 := h2 0 1 1 1 3
  have r44 := h2 0 1 1 2 0
  have r45 := h2 0 1 1 2 1
  have r46 := h2 0 1 1 2 2
  have r47 := h2 0 1 1 2 3
  have r48 := h2 0 1 2 0 0
  have r49 := h2 0 1 2 0 1
  have r50 := h2 0 1 2 0 2
  have r51 := h2 0 1 2 0 3
  have r52 := h2 0 1 2 1 2
  have r53 := h2 0 1 2 1 3
  have r54 := h2 0 1 2 2 0
  have r55 := h2 0 1 2 2 1
  have r56 := h2 0 1 2 2 2
  have r57 := h2 0 1 2 2 3
  have r58 := h2 0 1 3 0 0
  have r59 := h2 0 1 3 0 1
  have r60 := h2 0 1 3 0 2
  have r61 := h2 0 1 3 0 3
  have r62 := h2 0 1 3 1 2
  have r63 := h2 0 1 3 1 3
  have r64 := h2 0 1 3 2 0
  have r65 := h2 0 1 3 2 1
  have r66 := h2 0 1 3 2 2
  have r67 := h2 0 1 3 2 3
  have r68 := h2 1 1 0 0 0
  have r69 := h2 1 1 1 0 0
  have r70 := h2 1 1 2 0 0
  have r71 := h2 1 1 3 0 0
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Jstd, Cst, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, td, t10, t20, t30, t21, t31, t32, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg, neg_mul, neg_zero] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 r40 r41 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52 r53 r54 r55 r56 r57 r58 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69 r70 r71
  have x0 : T 0 0 0 1 = 0 := by linear_combination (-1/2) * r12
  have x1 : T 0 0 0 2 = 0 := by linear_combination (1/2) * r1 + (1/2) * r6 + (1/2) * r11 + (-1/2) * r14 + (1/2) * r17 + (-1/2) * r36 + (1/2) * r47 + (-1/2) * r53 + (1/2) * r62
  have x2 : T 0 0 0 3 = 0 := by linear_combination (-1/2) * r0 + (-1/2) * r7 + (1/2) * r10 + (1) * r13 + (-1/2) * r20 + (1/2) * r37 + (1/2) * r46 + (-1/2) * r51 + (1/2) * r60
  have x3 : T 0 0 1 2 = 0 := by linear_combination (1/2) * r0 + (1/2) * r7 + (-1/2) * r10 + (1/2) * r20 + (-1/2) * r37 + (-1/2) * r46 + (1/2) * r51 + (-1/2) * r60
  have x4 : T 0 0 1 3 = 0 := by linear_combination (1/2) * r1 + (1/2) * r6 + (1/2) * r11 + (1/2) * r14 + (1/2) * r17 + (-1/2) * r36 + (1/2) * r47 + (-1/2) * r53 + (1/2) * r62
  have x5 : T 0 0 2 3 = 0 := by linear_combination (1/2) * r15
  have x6 : T 0 1 0 1 = 0 := by linear_combination (-1/2) * r16
  have x7 : T 0 1 0 2 = 0 := by linear_combination (-1/2) * r0 + (1/2) * r7 + (-1/2) * r10 + (-1/2) * r37 + (-1/2) * r46 + (1/2) * r51 + (-1/2) * r60
  have x8 : T 0 1 0 3 = 0 := by linear_combination (-1/2) * r1 + (1/2) * r6 + (1/2) * r11 + (1/2) * r14 + (1/2) * r17 + (-1/2) * r24 + (-1/2) * r36 + (1/2) * r47 + (-1/2) * r53 + (1/2) * r62
  have x9 : T 0 1 1 2 = 0 := by linear_combination (1/2) * r1 + (-1/2) * r6 + (-1/2) * r11 + (-1/2) * r14 + (1/2) * r17 + (1/2) * r24 + (1/2) * r36 + (-1/2) * r47 + (1/2) * r53 + (-1/2) * r62
  have x10 : T 0 1 1 3 = 0 := by linear_combination (-1/2) * r0 + (1/2) * r7 + (-1/2) * r10 + (1) * r18 + (-1/2) * r37 + (-1/2) * r46 + (1/2) * r51 + (-1/2) * r60
  have x11 : T 0 1 2 3 = 0 := by linear_combination (1/2) * r19
  have x12 : T 0 2 0 1 = 0 := by linear_combination (-1/2) * r20
  have x13 : T 0 2 0 2 = 0 := by linear_combination (-1/2) * r3 + (-1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r19 + (-1/2) * r22 + (1/2) * r25 + (1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (-1/2) * r48 + (1/2) * r59
  have x14 : T 0 2 0 3 = 0 := by linear_combination (-1/2) * r2 + (-1/2) * r5 + (-1/2) * r8 + (1/2) * r15 + (1/2) * r35 + (-1/2) * r44 + (-1/2) * r49 + (-1/2) * r58
  have x15 : T 0 2 1 2 = 0 := by linear_combination (1/2) * r2 + (1/2) * r5 + (1/2) * r8 + (-1/2) * r15 + (1) * r21 + (-1/2) * r35 + (1/2) * r44 + (1/2) * r49 + (1/2) * r58
  have x16 : T 0 2 1 3 = 0 := by linear_combination (-1/2) * r3 + (-1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r19 + (1/2) * r22 + (1/2) * r25 + (1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (-1/2) * r48 + (1/2) * r59
  have x17 : T 0 2 2 3 = 0 := by linear_combination (1/2) * r23
  have x18 : T 0 3 0 1 = 0 := by linear_combination (-1/2) * r24
  have x19 : T 0 3 0 2 = 0 := by linear_combination (1/2) * r2 + (-1/2) * r5 + (-1/2) * r8 + (1/2) * r35 + (-1/2) * r44 + (-1/2) * r49 + (-1/2) * r58
  have x20 : T 0 3 0 3 = 0 := by linear_combination (-1/2) * r3 + (1/2) * r4 + (-1/2) * r9 + (1/2) * r16 + (-1/2) * r22 + (1/2) * r25 + (-1/2) * r30 + (-1/2) * r33 + (-1/2) * r34 + (1/2) * r41 + (-1/2) * r42 + (-1/2) * r45 + (1/2) * r48 + (-1/2) * r59
  have x21 : T 0 3 1 2 = 0 := by linear_combination (1/2) * r3 + (-1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r22 + (1/2) * r25 + (1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (-1/2) * r48 + (1/2) * r59
  have x22 : T 0 3 1 3 = 0 := by linear_combination (1/2) * r2 + (-1/2) * r5 + (-1/2) * r8 + (1) * r26 + (1/2) * r35 + (-1/2) * r44 + (-1/2) * r49 + (-1/2) * r58
  have x23 : T 0 3 2 3 = 0 := by linear_combination (1/2) * r27
  have x24 : T 1 0 0 1 = 0 := by linear_combination (-1/2) * r1 + (-1/2) * r6 + (-1/2) * r11 + (1/2) * r14 + (-1/2) * r17 + (-1) * r28 + (1/2) * r36 + (-1/2) * r47 + (1/2) * r53 + (-1/2) * r62
  have x25 : T 1 0 0 2 = 0 := by linear_combination (-1/2) * r68
  have x26 : T 1 0 0 3 = 0 := by linear_combination (1/2) * r3 + (-1/2) * r4 + (-1/2) * r9 + (1/2) * r16 + (-1/2) * r19 + (1/2) * r22 + (-1/2) * r25 + (1/2) * r30 + (-1/2) * r33 + (1/2) * r34 + (1/2) * r41 + (-1/2) * r42 + (-1/2) * r45 + (-1/2) * r48 + (-1/2) * r59 + (1/2) * r69
  have x27 : T 1 0 1 2 = 0 := by linear_combination (-1/2) * r3 + (1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r19 + (-1/2) * r22 + (1/2) * r25 + (1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (1/2) * r48 + (1/2) * r59 + (-1/2) * r69
  have x28 : T 1 0 1 3 = 0 := by linear_combination (-1/2) * r12 + (1/2) * r15 + (1) * r32 + (1) * r35 + (-1/2) * r68
  have x29 : T 1 0 2 3 = 0 := by linear_combination (1/2) * r1 + (1/2) * r6 + (1/2) * r11 + (-1/2) * r14 + (1/2) * r17 + (1/2) * r36 + (1/2) * r47 + (-1/2) * r53 + (1/2) * r62
  have x30 : T 1 1 0 1 = 0 := by linear_combination (1/2) * r0 + (-1/2) * r7 + (1/2) * r10 + (1/2) * r37 + (-1) * r38 + (1/2) * r46 + (-1/2) * r51 + (1/2) * r60
  have x31 : T 1 1 0 2 = 0 := by linear_combination (-1/2) * r69
  have x32 : T 1 1 0 3 = 0 := by linear_combination (-1/2) * r2 + (-1/2) * r5 + (1/2) * r8 + (-1/2) * r12 + (1/2) * r15 + (1) * r32 + (1/2) * r35 + (1/2) * r44 + (1/2) * r49 + (-1/2) * r58 + (-1/2) * r68
  have x33 : T 1 1 1 2 = 0 := by linear_combination (1/2) * r2 + (1/2) * r5 + (-1/2) * r8 + (1/2) * r12 + (-1/2) * r15 + (-1) * r32 + (-1/2) * r35 + (1) * r40 + (1/2) * r44 + (-1/2) * r49 + (1/2) * r58 + (1/2) * r68
  have x34 : T 1 1 1 3 = 0 := by linear_combination (-1/2) * r16 + (1/2) * r19 + (1) * r42 + (1) * r45 + (-1/2) * r69
  have x35 : T 1 1 2 3 = 0 := by linear_combination (-1/2) * r0 + (1/2) * r7 + (-1/2) * r10 + (-1/2) * r37 + (1/2) * r46 + (1/2) * r51 + (-1/2) * r60
  have x36 : T 1 2 0 1 = 0 := by linear_combination (1/2) * r3 + (1/2) * r4 + (-1/2) * r9 + (1/2) * r16 + (-1/2) * r19 + (1/2) * r22 + (-1/2) * r25 + (-1/2) * r30 + (-1/2) * r33 + (-1/2) * r34 + (1/2) * r41 + (-1/2) * r42 + (-1/2) * r45 + (-1/2) * r48 + (-1/2) * r59
  have x37 : T 1 2 0 2 = 0 := by linear_combination (-1/2) * r70
  have x38 : T 1 2 0 3 = 0 := by linear_combination (1/2) * r1 + (-1/2) * r6 + (1/2) * r11 + (-1/2) * r14 + (1/2) * r17 + (1/2) * r36 + (1/2) * r47 + (-1/2) * r53 + (1/2) * r62 + (-1/2) * r71
  have x39 : T 1 2 1 2 = 0 := by linear_combination (-1/2) * r1 + (1/2) * r6 + (-1/2) * r11 + (1/2) * r14 + (-1/2) * r17 + (-1/2) * r36 + (-1/2) * r47 + (1) * r50 + (1/2) * r53 + (1) * r54 + (-1/2) * r62 + (1/2) * r71
  have x40 : T 1 2 1 3 = 0 := by linear_combination (-1/2) * r20 + (1/2) * r23 + (1) * r52 + (1) * r55 + (-1/2) * r70
  have x41 : T 1 2 2 3 = 0 := by linear_combination (-1/2) * r3 + (-1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r19 + (-1/2) * r22 + (1/2) * r25 + (1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (-1/2) * r48 + (1) * r56 + (1/2) * r59
  have x42 : T 1 3 0 1 = 0 := by linear_combination (-1/2) * r2 + (1/2) * r5 + (1/2) * r8 + (-1/2) * r35 + (1/2) * r44 + (1/2) * r49 + (-1/2) * r58
  have x43 : T 1 3 0 2 = 0 := by linear_combination (-1/2) * r71
  have x44 : T 1 3 0 3 = 0 := by linear_combination (-1/2) * r0 + (-1/2) * r7 + (-1/2) * r10 + (1/2) * r20 + (-1/2) * r23 + (-1/2) * r37 + (1/2) * r46 + (1/2) * r51 + (-1) * r52 + (-1) * r55 + (1/2) * r60 + (1) * r64 + (1/2) * r70
  have x45 : T 1 3 1 2 = 0 := by linear_combination (1/2) * r0 + (1/2) * r7 + (1/2) * r10 + (-1/2) * r20 + (1/2) * r23 + (1/2) * r37 + (-1/2) * r46 + (-1/2) * r51 + (1) * r52 + (1) * r55 + (1/2) * r60 + (-1/2) * r70
  have x46 : T 1 3 1 3 = 0 := by linear_combination (-1/2) * r24 + (1/2) * r27 + (1) * r62 + (1) * r65 + (-1/2) * r71
  have x47 : T 1 3 2 3 = 0 := by linear_combination (1/2) * r2 + (-1/2) * r5 + (-1/2) * r8 + (1/2) * r35 + (-1/2) * r44 + (-1/2) * r49 + (-1/2) * r58 + (1) * r66
  have x48 : T 2 0 0 1 = 0 := by linear_combination (1/2) * r0 + (1/2) * r7 + (-1/2) * r10 + (-1) * r13 + (1/2) * r20 + (-1) * r29 + (-1/2) * r37 + (-1/2) * r46 + (1/2) * r51 + (-1/2) * r60
  have x49 : T 2 0 0 2 = 0 := by linear_combination (-1/2) * r3 + (1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r19 + (-1/2) * r22 + (1/2) * r25 + (-1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (1/2) * r48 + (1/2) * r59 + (-1/2) * r69
  have x50 : T 2 0 0 3 = 0 := by linear_combination (-1) * r12 + (1/2) * r15 + (-1) * r31 + (1) * r32 + (1) * r35 + (-1/2) * r68
  have x51 : T 2 0 1 2 = 0 := by linear_combination (1/2) * r12 + (-1) * r32 + (1/2) * r68
  have x52 : T 2 0 1 3 = 0 := by linear_combination (-1/2) * r3 + (1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r19 + (-1/2) * r22 + (1/2) * r25 + (-1/2) * r30 + (-1/2) * r33 + (-1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (1/2) * r48 + (1/2) * r59 + (-1/2) * r69
  have x53 : T 2 0 2 3 = 0 := by linear_combination (-1/2) * r0 + (-1/2) * r7 + (1/2) * r10 + (-1/2) * r20 + (-1/2) * r37 + (1/2) * r46 + (-1/2) * r51 + (1/2) * r60
  have x54 : T 2 1 0 1 = 0 := by linear_combination (1/2) * r1 + (-1/2) * r6 + (-1/2) * r11 + (-1/2) * r14 + (-1/2) * r17 + (1/2) * r24 + (1/2) * r36 + (-1) * r39 + (-1/2) * r47 + (1/2) * r53 + (-1/2) * r62
  have x55 : T 2 1 0 2 = 0 := by linear_combination (1/2) * r2 + (1/2) * r5 + (-1/2) * r8 + (1/2) * r12 + (-1/2) * r15 + (-1) * r32 + (-1/2) * r35 + (1/2) * r44 + (-1/2) * r49 + (1/2) * r58 + (1/2) * r68
  have x56 : T 2 1 0 3 = 0 := by linear_combination (-1) * r16 + (1/2) * r19 + (-1) * r41 + (1) * r42 + (1) * r45 + (-1/2) * r69
  have x57 : T 2 1 1 2 = 0 := by linear_combination (1/2) * r16 + (-1) * r42 + (1/2) * r69
  have x58 : T 2 1 1 3 = 0 := by linear_combination (1/2) * r2 + (1/2) * r5 + (-1/2) * r8 + (1/2) * r12 + (-1/2) * r15 + (-1) * r32 + (-1/2) * r35 + (-1) * r43 + (-1/2) * r44 + (-1/2) * r49 + (1/2) * r58 + (1/2) * r68
  have x59 : T 2 1 2 3 = 0 := by linear_combination (-1/2) * r1 + (1/2) * r6 + (1/2) * r11 + (1/2) * r14 + (-1/2) * r17 + (-1/2) * r24 + (-1/2) * r36 + (-1/2) * r47 + (-1/2) * r53 + (1/2) * r62
  have x60 : T 2 2 0 1 = 0 := by linear_combination (1/2) * r2 + (1/2) * r5 + (1/2) * r8 + (-1/2) * r15 + (-1/2) * r35 + (1/2) * r44 + (-1/2) * r49 + (1/2) * r58
  have x61 : T 2 2 0 2 = 0 := by linear_combination (-1/2) * r1 + (1/2) * r6 + (-1/2) * r11 + (1/2) * r14 + (-1/2) * r17 + (-1/2) * r36 + (-1/2) * r47 + (1/2) * r53 + (1) * r54 + (-1/2) * r62 + (1/2) * r71
  have x62 : T 2 2 0 3 = 0 := by linear_combination (-1) * r20 + (1/2) * r23 + (-1) * r51 + (1) * r52 + (1) * r55 + (-1/2) * r70
  have x63 : T 2 2 1 2 = 0 := by linear_combination (1/2) * r20 + (-1) * r52 + (1/2) * r70
  have x64 : T 2 2 1 3 = 0 := by linear_combination (-1/2) * r1 + (1/2) * r6 + (-1/2) * r11 + (1/2) * r14 + (-1/2) * r17 + (-1/2) * r36 + (-1/2) * r47 + (-1/2) * r53 + (-1/2) * r62 + (1/2) * r71
  have x65 : T 2 2 2 3 = 0 := by linear_combination (-1/2) * r2 + (-1/2) * r5 + (-1/2) * r8 + (1/2) * r15 + (-1) * r21 + (1/2) * r35 + (-1/2) * r44 + (-1/2) * r49 + (-1) * r57 + (-1/2) * r58
  have x66 : T 2 3 0 1 = 0 := by linear_combination (1/2) * r3 + (-1/2) * r4 + (1/2) * r9 + (-1/2) * r16 + (1/2) * r22 + (-1/2) * r25 + (1/2) * r30 + (1/2) * r33 + (1/2) * r34 + (-1/2) * r41 + (1/2) * r42 + (1/2) * r45 + (-1/2) * r48 + (-1/2) * r59
  have x67 : T 2 3 0 2 = 0 := by linear_combination (1/2) * r0 + (1/2) * r7 + (1/2) * r10 + (-1/2) * r20 + (1/2) * r23 + (1/2) * r37 + (-1/2) * r46 + (-1/2) * r51 + (1) * r52 + (1) * r55 + (-1/2) * r60 + (-1/2) * r70
  have x68 : T 2 3 0 3 = 0 := by linear_combination (-1) * r24 + (1/2) * r27 + (-1) * r61 + (1) * r62 + (1) * r65 + (-1/2) * r71
  have x69 : T 2 3 1 2 = 0 := by linear_combination (1/2) * r24 + (-1) * r62 + (1/2) * r71
  have x70 : T 2 3 1 3 = 0 := by linear_combination (1/2) * r0 + (1/2) * r7 + (1/2) * r10 + (-1/2) * r20 + (1/2) * r23 + (1/2) * r37 + (-1/2) * r46 + (-1/2) * r51 + (1) * r52 + (1) * r55 + (-1/2) * r60 + (-1) * r63 + (-1) * r64 + (-1/2) * r70
  have x71 : T 2 3 2 3 = 0 := by linear_combination (-1/2) * r3 + (1/2) * r4 + (-1/2) * r9 + (1/2) * r16 + (-1/2) * r22 + (-1/2) * r25 + (-1/2) * r30 + (-1/2) * r33 + (-1/2) * r34 + (1/2) * r41 + (-1/2) * r42 + (-1/2) * r45 + (1/2) * r48 + (-1/2) * r59 + (-1) * r67
  have hx : ∀ i a, T i a 0 1 = 0 ∧ T i a 0 2 = 0 ∧ T i a 0 3 = 0 ∧ T i a 1 2 = 0 ∧ T i a 1 3 = 0 ∧ T i a 2 3 = 0 := by
    intro i a
    fin_cases i <;> fin_cases a
    · exact ⟨x0, x1, x2, x3, x4, x5⟩
    · exact ⟨x6, x7, x8, x9, x10, x11⟩
    · exact ⟨x12, x13, x14, x15, x16, x17⟩
    · exact ⟨x18, x19, x20, x21, x22, x23⟩
    · exact ⟨x24, x25, x26, x27, x28, x29⟩
    · exact ⟨x30, x31, x32, x33, x34, x35⟩
    · exact ⟨x36, x37, x38, x39, x40, x41⟩
    · exact ⟨x42, x43, x44, x45, x46, x47⟩
    · exact ⟨x48, x49, x50, x51, x52, x53⟩
    · exact ⟨x54, x55, x56, x57, x58, x59⟩
    · exact ⟨x60, x61, x62, x63, x64, x65⟩
    · exact ⟨x66, x67, x68, x69, x70, x71⟩
  intro i a b c
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hx i a
  fin_cases b <;> fin_cases c <;>
    simp [td, t10, t20, t30, t21, t31, t32, h01, h02, h03, h12, h13, h23]


set_option maxHeartbeats 800000 in
/-- **Algebraic Ricci-flatness.** An algebraic curvature tensor on `ℝ⁴` (`R u v w z = ⟨R(u,v)w, z⟩`)
with `R(u,v)` killing the three forms `W_i = ⟪I_i ·, ·⟫` of `Jstd` has zero Ricci contraction. -/
theorem ricci_zero (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA1 : ∀ u v w z, R u v w z = -R v u w z)
    (hA2 : ∀ u v w z, R u v w z = -R u v z w)
    (hP : ∀ u v w z, R u v w z = R w z u v)
    (hB : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0)
    (hR : ∀ i u v w z, ∑ c, (R u v w c * Jstd i c z + Jstd i w c * R u v z c) = 0) :
    ∀ v w, ∑ a, R a v w a = 0 := by
  have d1 : ∀ u w z, R u u w z = 0 := fun u w z => by have := hA1 u u w z; linarith
  have d2 : ∀ u v w, R u v w w = 0 := fun u v w => by have := hA2 u v w w; linarith
  have q0110 : R 0 1 1 0 = -R 0 1 0 1 := by linarith [hA2 0 1 1 0]
  have q0120 : R 0 1 2 0 = -R 0 1 0 2 := by linarith [hA2 0 1 2 0]
  have q0121 : R 0 1 2 1 = -R 0 1 1 2 := by linarith [hA2 0 1 2 1]
  have q0130 : R 0 1 3 0 = -R 0 1 0 3 := by linarith [hA2 0 1 3 0]
  have q0131 : R 0 1 3 1 = -R 0 1 1 3 := by linarith [hA2 0 1 3 1]
  have q0132 : R 0 1 3 2 = -R 0 1 2 3 := by linarith [hA2 0 1 3 2]
  have q0201 : R 0 2 0 1 = R 0 1 0 2 := by linarith [hP 0 2 0 1]
  have q0210 : R 0 2 1 0 = -R 0 1 0 2 := by linarith [hA2 0 2 1 0, hP 0 2 0 1]
  have q0220 : R 0 2 2 0 = -R 0 2 0 2 := by linarith [hA2 0 2 2 0]
  have q0221 : R 0 2 2 1 = -R 0 2 1 2 := by linarith [hA2 0 2 2 1]
  have q0230 : R 0 2 3 0 = -R 0 2 0 3 := by linarith [hA2 0 2 3 0]
  have q0231 : R 0 2 3 1 = -R 0 2 1 3 := by linarith [hA2 0 2 3 1]
  have q0232 : R 0 2 3 2 = -R 0 2 2 3 := by linarith [hA2 0 2 3 2]
  have q0301 : R 0 3 0 1 = R 0 1 0 3 := by linarith [hP 0 3 0 1]
  have q0302 : R 0 3 0 2 = R 0 2 0 3 := by linarith [hP 0 3 0 2]
  have q0310 : R 0 3 1 0 = -R 0 1 0 3 := by linarith [hA2 0 3 1 0, hP 0 3 0 1]
  have q0320 : R 0 3 2 0 = -R 0 2 0 3 := by linarith [hA2 0 3 2 0, hP 0 3 0 2]
  have q0321 : R 0 3 2 1 = -R 0 3 1 2 := by linarith [hA2 0 3 2 1]
  have q0330 : R 0 3 3 0 = -R 0 3 0 3 := by linarith [hA2 0 3 3 0]
  have q0331 : R 0 3 3 1 = -R 0 3 1 3 := by linarith [hA2 0 3 3 1]
  have q0332 : R 0 3 3 2 = -R 0 3 2 3 := by linarith [hA2 0 3 3 2]
  have q1001 : R 1 0 0 1 = -R 0 1 0 1 := by linarith [hA1 1 0 0 1]
  have q1021 : R 1 0 2 1 = R 0 1 1 2 := by linarith [hA1 1 0 2 1, hA2 0 1 2 1]
  have q1031 : R 1 0 3 1 = R 0 1 1 3 := by linarith [hA1 1 0 3 1, hA2 0 1 3 1]
  have q1201 : R 1 2 0 1 = R 0 1 1 2 := by linarith [hP 1 2 0 1]
  have q1202 : R 1 2 0 2 = R 0 2 1 2 := by linarith [hP 1 2 0 2]
  have q1203 : R 1 2 0 3 = R 0 3 1 2 := by linarith [hP 1 2 0 3]
  have q1220 : R 1 2 2 0 = -R 0 2 1 2 := by linarith [hA2 1 2 2 0, hP 1 2 0 2]
  have q1221 : R 1 2 2 1 = -R 1 2 1 2 := by linarith [hA2 1 2 2 1]
  have q1230 : R 1 2 3 0 = -R 0 3 1 2 := by linarith [hA2 1 2 3 0, hP 1 2 0 3]
  have q1231 : R 1 2 3 1 = -R 1 2 1 3 := by linarith [hA2 1 2 3 1]
  have q1232 : R 1 2 3 2 = -R 1 2 2 3 := by linarith [hA2 1 2 3 2]
  have q1301 : R 1 3 0 1 = R 0 1 1 3 := by linarith [hP 1 3 0 1]
  have q1302 : R 1 3 0 2 = R 0 2 1 3 := by linarith [hP 1 3 0 2]
  have q1303 : R 1 3 0 3 = R 0 3 1 3 := by linarith [hP 1 3 0 3]
  have q1321 : R 1 3 2 1 = -R 1 2 1 3 := by linarith [hA2 1 3 2 1, hP 1 3 1 2]
  have q1330 : R 1 3 3 0 = -R 0 3 1 3 := by linarith [hA2 1 3 3 0, hP 1 3 0 3]
  have q1331 : R 1 3 3 1 = -R 1 3 1 3 := by linarith [hA2 1 3 3 1]
  have q1332 : R 1 3 3 2 = -R 1 3 2 3 := by linarith [hA2 1 3 3 2]
  have q2002 : R 2 0 0 2 = -R 0 2 0 2 := by linarith [hA1 2 0 0 2]
  have q2012 : R 2 0 1 2 = -R 0 2 1 2 := by linarith [hA1 2 0 1 2]
  have q2013 : R 2 0 1 3 = -R 0 2 1 3 := by linarith [hA1 2 0 1 3]
  have q2032 : R 2 0 3 2 = R 0 2 2 3 := by linarith [hA1 2 0 3 2, hA2 0 2 3 2]
  have q2102 : R 2 1 0 2 = -R 0 2 1 2 := by linarith [hA1 2 1 0 2, hP 1 2 0 2]
  have q2112 : R 2 1 1 2 = -R 1 2 1 2 := by linarith [hA1 2 1 1 2]
  have q2132 : R 2 1 3 2 = R 1 2 2 3 := by linarith [hA1 2 1 3 2, hA2 1 2 3 2]
  have q2301 : R 2 3 0 1 = R 0 1 2 3 := by linarith [hP 2 3 0 1]
  have q2302 : R 2 3 0 2 = R 0 2 2 3 := by linarith [hP 2 3 0 2]
  have q2303 : R 2 3 0 3 = R 0 3 2 3 := by linarith [hP 2 3 0 3]
  have q2312 : R 2 3 1 2 = R 1 2 2 3 := by linarith [hP 2 3 1 2]
  have q2320 : R 2 3 2 0 = -R 0 2 2 3 := by linarith [hA2 2 3 2 0, hP 2 3 0 2]
  have q2321 : R 2 3 2 1 = -R 1 2 2 3 := by linarith [hA2 2 3 2 1, hP 2 3 1 2]
  have q2330 : R 2 3 3 0 = -R 0 3 2 3 := by linarith [hA2 2 3 3 0, hP 2 3 0 3]
  have q2331 : R 2 3 3 1 = -R 1 3 2 3 := by linarith [hA2 2 3 3 1, hP 2 3 1 3]
  have q2332 : R 2 3 3 2 = -R 2 3 2 3 := by linarith [hA2 2 3 3 2]
  have q3003 : R 3 0 0 3 = -R 0 3 0 3 := by linarith [hA1 3 0 0 3]
  have q3013 : R 3 0 1 3 = -R 0 3 1 3 := by linarith [hA1 3 0 1 3]
  have q3023 : R 3 0 2 3 = -R 0 3 2 3 := by linarith [hA1 3 0 2 3]
  have q3103 : R 3 1 0 3 = -R 0 3 1 3 := by linarith [hA1 3 1 0 3, hP 1 3 0 3]
  have q3113 : R 3 1 1 3 = -R 1 3 1 3 := by linarith [hA1 3 1 1 3]
  have q3123 : R 3 1 2 3 = -R 1 3 2 3 := by linarith [hA1 3 1 2 3]
  have q3203 : R 3 2 0 3 = -R 0 3 2 3 := by linarith [hA1 3 2 0 3, hP 2 3 0 3]
  have q3213 : R 3 2 1 3 = -R 1 3 2 3 := by linarith [hA1 3 2 1 3, hP 2 3 1 3]
  have q3223 : R 3 2 2 3 = -R 2 3 2 3 := by linarith [hA1 3 2 2 3]
  have r0 := hB 0 1 2 3
  have r1 := hR 0 0 1 0 2
  have r2 := hR 0 0 1 0 3
  have r3 := hR 0 0 2 0 2
  have r4 := hR 0 0 2 0 3
  have r5 := hR 0 0 3 0 2
  have r6 := hR 0 0 3 0 3
  have r7 := hR 0 1 2 0 2
  have r8 := hR 0 1 2 0 3
  have r9 := hR 0 1 3 0 3
  have r10 := hR 0 2 3 0 2
  have r11 := hR 0 2 3 0 3
  have r12 := hR 1 0 1 0 3
  have r13 := hR 1 0 2 0 3
  have r14 := hR 1 0 3 0 3
  have r15 := hR 1 2 3 0 3
  simp only [Fin.sum_univ_four, Jstd, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, d1, d2, q0110, q0120, q0121, q0130, q0131, q0132, q0201, q0210, q0220, q0221, q0230, q0231, q0232, q0301, q0302, q0310, q0320, q0321, q0330, q0331, q0332, q1001, q1021, q1031, q1201, q1202, q1203, q1220, q1221, q1230, q1231, q1232, q1301, q1302, q1303, q1321, q1330, q1331, q1332, q2002, q2012, q2013, q2032, q2102, q2112, q2132, q2301, q2302, q2303, q2312, q2320, q2321, q2330, q2331, q2332, q3003, q3013, q3023, q3103, q3113, q3123, q3203, q3213, q3223, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg, neg_mul, neg_zero] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  have x00 : ∑ a, R a 0 0 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q1001, q2002, q3003]
    linear_combination (-1) * r0 + (1) * r4 + (-1) * r5 + (-1) * r12
  have x01 : ∑ a, R a 0 1 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q2012, q3013]
    linear_combination (1) * r3 + (1) * r6
  have x02 : ∑ a, R a 0 2 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q1021, q3023]
    linear_combination (-1) * r1 + (1) * r14
  have x03 : ∑ a, R a 0 3 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q1031, q2032]
    linear_combination (-1) * r2 + (-1) * r13
  have x10 : ∑ a, R a 1 0 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q2102, q3103]
    linear_combination (1) * r3 + (1) * r6
  have x11 : ∑ a, R a 1 1 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0110, q2112, q3113]
    linear_combination (-1) * r0 + (1) * r7 + (1) * r9 + (-1) * r12
  have x12 : ∑ a, R a 1 2 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0120, q3123]
    linear_combination (1) * r11 + (-1) * r13
  have x13 : ∑ a, R a 1 3 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0130, q2132]
    linear_combination (-1) * r10 + (-1) * r14
  have x20 : ∑ a, R a 2 0 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q1201, q3203]
    linear_combination (-1) * r1 + (1) * r14
  have x21 : ∑ a, R a 2 1 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0210, q3213]
    linear_combination (1) * r11 + (-1) * r13
  have x22 : ∑ a, R a 2 2 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0220, q1221, q3223]
    linear_combination (-1) * r0 + (1) * r4 + (1) * r7 + (1) * r15
  have x23 : ∑ a, R a 2 3 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0230, q1231]
    linear_combination (-1) * r3 + (1) * r8
  have x30 : ∑ a, R a 3 0 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q1301, q2302]
    linear_combination (-1) * r2 + (-1) * r13
  have x31 : ∑ a, R a 3 1 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0310, q2312]
    linear_combination (-1) * r10 + (-1) * r14
  have x32 : ∑ a, R a 3 2 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0320, q1321]
    linear_combination (-1) * r3 + (1) * r8
  have x33 : ∑ a, R a 3 3 a = 0 := by
    simp only [Fin.sum_univ_four]
    simp only [d1, d2, q0330, q1331, q2332]
    linear_combination (-1) * r0 + (-1) * r5 + (1) * r9 + (1) * r15
  intro v w
  fin_cases v <;> fin_cases w <;> assumption

end EinsteinSmallDiameter.Existence.CoreRicciFlatAux
