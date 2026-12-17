import EinsteinSmallDiameter.Construction.Tubes

/-!
# Paths in `H` that stay away from the planes

Used for the diameter bound; also gives the path
connectedness of `{y ∈ H : r(y) > R}` needed by L3's `Construction.bulk_connected`.

Notation (`Construction/Tubes.lean`): `Xpl L2 L3 LT p y ∈ ℝ³` the transverse coordinates of the
plane `p`, `rPlane = |Xpl|`, `rmin = inf_p rPlane`. Base coordinates are `y², y³, y⁴, y⁵` (`Fin 6`
indices `1, 2, 3, 4`); `y², y⁴` have scale `L₂`, `y³, y⁵` scale `L₃`.

**Moves.** `move y i t = y · a_i(t)` with `a_i(t)` the point with `i`-th coordinate `t` and all other
coordinates `0`; `t ↦ a_i(t)` is a one-parameter subgroup, so `t ↦ move y i t` is the
integral curve of the left-invariant field `E_{i+1}` (unit `g₀`-speed after scaling by `L`). In
coordinates only `y^i` changes by `t`, except: `i = 2` (`y³`) also adds `y² t` to `y¹`; `i = 3`
(`y⁴`) adds `y³ t` to `y⁶`; `i = 4` (`y⁵`) adds `y⁴ t` to `y¹` and `y² t` to `y⁶`.

**Own and tangent base coordinates of a family** (`Nil.plane`, `Nil.Fam.par`): `σ` (`F0`): own
`y⁴, y⁵`; `σθ₃` (`F3`): own `y², y³`; `σθ₁` (`F1`): own `y², y⁵`; `σθ₂` (`F2`): own `y³, y⁴`.
For every family the bad residues of the own coordinates form a coset of `2ℤ`, and the union over
the two families owning a coordinate is `ℤ`.

**Relation of radii (answer to L3).** Path connectedness of `{r > R}` is proved here for
`R < L_T/16` (`isPathConnected_rmin_gt`); `Params` allows `R < r₁ ≤ L_T/4`. In the application
`R = R₁ g_s ≪ L_T`, so L3 should add `16 R ≤ L_T` (or `R ≤ L_T/16`) to `Params` (true for the
constants used there). For `L_T/16 ≤ R < L_T/4` the drift of the third transverse coordinate along
tangent moves (`Xpl_move_tangent`) can destroy the bound; I do not claim the statement there.
-/

namespace EinsteinSmallDiameter
namespace Assembly

open Nil Construction

/-- The point of `H` with `i`-th coordinate `t`, others `0` (a one-parameter subgroup). -/
def axisPt (i : Fin 6) (t : ℝ) : H :=
  ⟨if i = 0 then t else 0, if i = 1 then t else 0, if i = 2 then t else 0,
    if i = 3 then t else 0, if i = 4 then t else 0, if i = 5 then t else 0⟩

/-- The move `t ↦ y · a_i(t)` along the left-invariant field `E_{i+1}`. -/
def move (y : H) (i : Fin 6) (t : ℝ) : H := y * axisPt i t

/-- Apply a list of moves `(i, t)` in order. -/
def runMoves (y : H) (ms : List (Fin 6 × ℝ)) : H := ms.foldl (fun z m ↦ move z m.1 m.2) y

/-- Every intermediate point of every move of the list `ms` started at `y` lies in `S`. -/
def MovesStayIn (S : Set H) (y : H) (ms : List (Fin 6 × ℝ)) : Prop :=
  ∀ k (hk : k < ms.length), ∀ s ∈ Set.Icc (0 : ℝ) 1,
    move (runMoves y (ms.take k)) (ms.get ⟨k, hk⟩).1 (s * (ms.get ⟨k, hk⟩).2) ∈ S

/-- A real number is *good* if it is at distance `≥ 1/4` from every integer. -/
def Good (u : ℝ) : Prop := ∀ m : ℤ, 1 / 4 ≤ |u - m|

/-- All four base coordinates are good (the *grid*). -/
def AllGood (y : H) : Prop := Good y.y2 ∧ Good y.y3 ∧ Good y.y4 ∧ Good y.y5

/-- The own base coordinates (`Fin 6` indices) of a family. -/
def Own : Fam → Fin 6 → Prop
  | .F0, i => i = 3 ∨ i = 4
  | .F3, i => i = 1 ∨ i = 2
  | .F1, i => i = 1 ∨ i = 4
  | .F2, i => i = 2 ∨ i = 3

/-- The length scale of a base coordinate: `L₂` for `y², y⁴`, `L₃` for `y³, y⁵`. -/
def scaleOf (L2 L3 : ℝ) (i : Fin 6) : ℝ := if i = 1 ∨ i = 3 then L2 else L3

/-- A map into `H` is continuous when its six coordinates are. -/
theorem continuous_of_coords' {X : Type*} [TopologicalSpace X] {f : X → H}
    (h1 : Continuous fun x => (f x).y1) (h2 : Continuous fun x => (f x).y2)
    (h3 : Continuous fun x => (f x).y3) (h4 : Continuous fun x => (f x).y4)
    (h5 : Continuous fun x => (f x).y5) (h6 : Continuous fun x => (f x).y6) :
    Continuous f := by
  refine continuous_induced_rng.2 ?_
  have : (toE6 ∘ f) = fun x => WithLp.toLp 2 ![(f x).y1, (f x).y2, (f x).y3, (f x).y4, (f x).y5, (f x).y6] := rfl
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> assumption

/-- Explicit inverse of `Phi F`. -/
def PhiInv : Fam → H → H
  | .F0 => id | .F3 => Phi3inv | .F1 => Phi1inv | .F2 => Phi2inv

/-- Auxiliary (see the proof of the lemmas below). -/
theorem Phi_inv_eq (F : Fam) (y : H) : (Phi F)⁻¹ y = PhiInv F y := by
  cases F
  · rfl
  · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi3_inv y).symm
  · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi1_inv y).symm
  · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Phi2_inv y).symm

/-- Auxiliary (see the proof of the lemmas below). -/
theorem Xpl_eq (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) : Xpl L2 L3 LT p y =
    (L2 * (PhiInv p.F y).y4 - L2 * p.a, L3 * (PhiInv p.F y).y5 - L3 * p.b,
     LT * ((PhiInv p.F y).y6 - p.c - (PhiInv p.F y).y2 * ((PhiInv p.F y).y5 - p.b)
       - (PhiInv p.F y).y3 * ((PhiInv p.F y).y4 - p.a))) := by
  rw [Prod.ext_iff, Prod.ext_iff, Xpl_fst, Xpl_snd, Xpl_thd, Phi_inv_eq]
  simp

/-- Auxiliary (see the proof of the lemmas below). -/
theorem mv_y1 (y : H) (i : Fin 6) (t : ℝ) : (move y i t).y1 = y.y1 + (if i = 0 then t else 0) + y.y2 * (if i = 2 then t else 0) + y.y4 * (if i = 4 then t else 0) := by
  simp [move, axisPt]
/-- Auxiliary (see the proof of the lemmas below). -/
theorem mv_y2 (y : H) (i : Fin 6) (t : ℝ) : (move y i t).y2 = y.y2 + (if i = 1 then t else 0) := by simp [move, axisPt]
/-- Auxiliary (see the proof of the lemmas below). -/
theorem mv_y3 (y : H) (i : Fin 6) (t : ℝ) : (move y i t).y3 = y.y3 + (if i = 2 then t else 0) := by simp [move, axisPt]
/-- Auxiliary (see the proof of the lemmas below). -/
theorem mv_y4 (y : H) (i : Fin 6) (t : ℝ) : (move y i t).y4 = y.y4 + (if i = 3 then t else 0) := by simp [move, axisPt]
/-- Auxiliary (see the proof of the lemmas below). -/
theorem mv_y5 (y : H) (i : Fin 6) (t : ℝ) : (move y i t).y5 = y.y5 + (if i = 4 then t else 0) := by simp [move, axisPt]
/-- Auxiliary (see the proof of the lemmas below). -/
theorem mv_y6 (y : H) (i : Fin 6) (t : ℝ) : (move y i t).y6 = y.y6 + (if i = 5 then t else 0) + y.y2 * (if i = 4 then t else 0) + y.y3 * (if i = 3 then t else 0) := by
  simp [move, axisPt]


/-- Auxiliary (see the proof of the lemmas below). -/
macro "xsimp" : tactic => `(tactic| (simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6, scaleOf]; simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]; ring_nf))

/-- Auxiliary (see the proof of the lemmas below). -/
theorem drift1 {L2 L3 LT x1 x2 d t : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (h : d = ε * (LT * t * (x1 / L2))) : |d| ≤ LT * (|x1| / L2 + |x2| / L3) * |t| := by
  have : |d| = LT * (|x1| / L2) * |t| := by
    rw [h, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hT, abs_of_pos h2]
    rcases hε with rfl | rfl <;> simp <;> ring
  rw [this]
  have : 0 ≤ LT * (|x2| / L3) * |t| := by positivity
  nlinarith

/-- Auxiliary (see the proof of the lemmas below). -/
theorem drift2 {L2 L3 LT x1 x2 d t : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (h : d = ε * (LT * t * (x2 / L3))) : |d| ≤ LT * (|x1| / L2 + |x2| / L3) * |t| := by
  have : |d| = LT * (|x2| / L3) * |t| := by
    rw [h, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hT, abs_of_pos h3]
    rcases hε with rfl | rfl <;> simp <;> ring
  rw [this]
  have : 0 ≤ LT * (|x1| / L2) * |t| := by positivity
  nlinarith

/-- The base coordinate of index `j ∈ {1,2,3,4}`: `y², y³, y⁴, y⁵`. -/
def bc (j : Fin 6) (y : H) : ℝ :=
  if j = 1 then y.y2 else if j = 2 then y.y3 else if j = 3 then y.y4 else y.y5

/-- Auxiliary (see the proof of the lemmas below). -/
theorem bc_move (j i : Fin 6) (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) (y : H) (t : ℝ) :
    bc j (move y i t) = bc j y + (if i = j then t else 0) := by
  rcases hj with rfl | rfl | rfl | rfl <;>
  · simp only [bc, mv_y2, mv_y3, mv_y4, mv_y5]
    fin_cases i <;> simp

/-- Auxiliary (see the proof of the lemmas below). -/
theorem Xpl_base (L2 L3 LT : ℝ) (p : PlaneIdx) :
    ∃ (u v : Fin 6) (σ1 σ2 : ℝ) (n1 n2 : ℤ), (u = 1 ∨ u = 3) ∧ (v = 2 ∨ v = 4) ∧
      (σ1 = 1 ∨ σ1 = -1) ∧ (σ2 = 1 ∨ σ2 = -1) ∧ (∀ i, Own p.F i ↔ i = u ∨ i = v) ∧
      ∀ y, (Xpl L2 L3 LT p y).1 = L2 * (σ1 * bc u y - n1) ∧
        (Xpl L2 L3 LT p y).2.1 = L3 * (σ2 * bc v y - n2) := by
  obtain ⟨F, a, b, c, par⟩ := p
  cases F
  · refine ⟨3, 4, 1, 1, a, b, by simp, by simp, by simp, by simp, ?_, fun y => ?_⟩
    · intro i; simp only [Own]; try tauto
    · simp [Xpl_eq, PhiInv, bc]; constructor <;> ring
  · refine ⟨1, 2, 1, 1, a + 1, b + 1, by simp, by simp, by simp, by simp, ?_, fun y => ?_⟩
    · intro i; simp only [Own]; try tauto
    · simp [Xpl_eq, PhiInv, Phi3inv, bc]; constructor <;> ring
  · refine ⟨1, 4, 1, -1, a, b - 1, by simp, by simp, by simp, by simp, ?_, fun y => ?_⟩
    · intro i; simp only [Own]; try tauto
    · simp [Xpl_eq, PhiInv, Phi1inv, bc]; constructor <;> ring
  · refine ⟨3, 2, 1, 1, a + 1, b, by simp, by simp, by simp, by simp, ?_, fun y => ?_⟩
    · intro i; simp only [Own]; try tauto
    · simp [Xpl_eq, PhiInv, Phi2inv, bc]; constructor <;> ring

/-- Auxiliary (see the proof of the lemmas below). -/
theorem good_bc {y : H} (hy : AllGood y) {j : Fin 6} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) :
    Good (bc j y) := by
  rcases hj with rfl | rfl | rfl | rfl
  · exact hy.1
  · exact hy.2.1
  · exact hy.2.2.1
  · exact hy.2.2.2

/-- Auxiliary (see the proof of the lemmas below). -/
theorem good_sigma {u σ : ℝ} (hu : Good u) (hσ : σ = 1 ∨ σ = -1) (n : ℤ) : 1 / 4 ≤ |σ * u - n| := by
  rcases hσ with rfl | rfl
  · simpa using hu n
  · have := hu (-n)
    rw [show -1 * u - (n : ℝ) = -(u - ((-n : ℤ) : ℝ)) by push_cast; ring, abs_neg]
    exact this


/-- Moves are continuous in the parameter (used to turn move lists into paths). -/
theorem continuous_move (y : H) (i : Fin 6) : Continuous fun t : ℝ ↦ move y i t := by
  apply continuous_of_coords' <;>
  · simp only [move, axisPt, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6]
    fin_cases i <;> simp <;> fun_prop

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem axisPt_zero (i : Fin 6) : axisPt i 0 = 1 := by
  ext <;> simp [axisPt] <;> rfl

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem move_zero (y : H) (i : Fin 6) : move y i 0 = y := by
  simp [move, axisPt_zero]

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem runMoves_cons (y : H) (m : Fin 6 × ℝ) (ms : List (Fin 6 × ℝ)) :
    runMoves y (m :: ms) = runMoves (move y m.1 m.2) ms := rfl

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem runMoves_nil (y : H) : runMoves y [] = y := rfl

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem MovesStayIn_nil (S : Set H) (y : H) : MovesStayIn S y [] := by
  intro k hk; simp at hk

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem MovesStayIn_cons_iff (S : Set H) (y : H) (m : Fin 6 × ℝ) (ms : List (Fin 6 × ℝ)) :
    MovesStayIn S y (m :: ms) ↔
      (∀ s ∈ Set.Icc (0 : ℝ) 1, move y m.1 (s * m.2) ∈ S) ∧ MovesStayIn S (move y m.1 m.2) ms := by
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun k hk s hs => ?_⟩
    · simpa [runMoves_nil] using h 0 (by simp) s hs
    · simpa [runMoves_cons] using h (k + 1) (by simpa using hk) s hs
  · rintro ⟨h0, h1⟩ k hk s hs
    cases k with
    | zero => simpa [runMoves_nil] using h0 s hs
    | succ k => simpa [runMoves_cons] using h1 k (by simpa using hk) s hs

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem joinedIn_move {S : Set H} {y : H} (i : Fin 6) (t : ℝ)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, move y i (s * t) ∈ S) : JoinedIn S y (move y i t) := by
  let γ : Path (move y i (0 * t)) (move y i (1 * t)) :=
    { toFun := fun s => move y i (s * t)
      continuous_toFun := (continuous_move y i).comp (continuous_subtypeVal.mul continuous_const)
      source' := rfl
      target' := rfl }
  have h0 : move y i (0 * t) = y := by simp [move_zero]
  have h1 : move y i (1 * t) = move y i t := by simp
  refine ⟨γ.cast h0.symm h1.symm, fun s => ?_⟩
  exact h _ ⟨s.2.1, s.2.2⟩



/-- **D1 (exact).** `r_P ≥ |X_P¹|` and `r_P ≥ |X_P²|`: the transverse radius dominates the
two base components of the transverse coordinates.

Proof: `rPlane = √(X₁² + X₂² + X₃²)`; `Real.le_sqrt` / `Real.sqrt_le_sqrt` with `sq_abs`,
`Real.sqrt_sq_eq_abs`. -/
theorem rPlane_ge_base (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) :
    |(Xpl L2 L3 LT p y).1| ≤ rPlane L2 L3 LT p y ∧ |(Xpl L2 L3 LT p y).2.1| ≤ rPlane L2 L3 LT p y := by
  unfold rPlane
  constructor
  · apply Real.abs_le_sqrt; nlinarith [sq_nonneg (Xpl L2 L3 LT p y).2.1, sq_nonneg (Xpl L2 L3 LT p y).2.2]
  · apply Real.abs_le_sqrt; nlinarith [sq_nonneg (Xpl L2 L3 LT p y).1, sq_nonneg (Xpl L2 L3 LT p y).2.2]

/-- **D2 (exact).** Over the grid every plane is at transverse distance
`≥ min(L₂,L₃)/4`.

Proof: by cases on `p.F`, compute the base components of `Xpl` with `Xpl`, `XP`, `Phi`,
`Phi3inv`/`Phi1inv`/`Phi2inv` (the inverse is the explicit polynomial: `Phi3_inv` etc. and
`Equiv.Perm` inverse uniqueness), and the group law (`H.mul_y4`, `H.mul_y5`, inverse formula):
`σ`: `(L₂(y⁴−a), L₃(y⁵−b))`; `σθ₃`: `(L₂(y²−1−a), L₃(y³−1−b))`; `σθ₁`: `(L₂(y²−a), L₃(1−y⁵−b))`;
`σθ₂`: `(L₂(y⁴−1−a), L₃(y³−b))`, with `a, b ∈ ℤ`. In each case one component is
`L·(±y^j − integer)` with `y^j` good, so `|component| ≥ min(L₂,L₃)/4`; conclude with
`rPlane_ge_base`. -/
theorem allGood_rPlane_ge {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) {y : H} (hy : AllGood y)
    (p : PlaneIdx) : min L2 L3 / 4 ≤ rPlane L2 L3 LT p y := by
  obtain ⟨u, v, σ1, σ2, n1, n2, hu, hv, hs1, hs2, hown, hX⟩ := Xpl_base L2 L3 LT p
  have hg := good_sigma (good_bc hy (j := u) (by rcases hu with h | h <;> simp [h])) hs1 n1
  have h1 := (rPlane_ge_base L2 L3 LT p y).1
  rw [(hX y).1, abs_mul, abs_of_pos h2] at h1
  have : min L2 L3 ≤ L2 := min_le_left _ _
  nlinarith [min_le_left L2 L3, abs_nonneg (σ1 * bc u y - n1)]


/-- **D3 (exact), own moves.** Moving an own base coordinate `i` of the family of `p`
by `t` changes exactly one base component of `X_p`, by `± scaleOf i · t`, and lemmas the third
component unchanged (in the product chart, `E_{i+1} = ∂_{X^a}` up to a field tangent to the plane).

Proof: by cases on `p.F` and `i` (8 cases), expand `move`, `axisPt`, `Xpl`, `XP`, `Phi…inv`
(`simp` with `H.mul_y1 … H.mul_y6`) and close with `ring`. By hand: `σ`, `y⁴`
(`ΔX₃ = L_T(y³t − y³t) = 0`), `σθ₁`, `y⁵` (`ΔX₃ = L_T(y⁴t − y⁴t) = 0`). -/
theorem Xpl_move_own {L2 L3 LT : ℝ} (p : PlaneIdx) {i : Fin 6} (hi : Own p.F i) (y : H) (t : ℝ) :
    (Xpl L2 L3 LT p (move y i t)).2.2 = (Xpl L2 L3 LT p y).2.2 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (((Xpl L2 L3 LT p (move y i t)).1 = (Xpl L2 L3 LT p y).1 + s * scaleOf L2 L3 i * t ∧
            (Xpl L2 L3 LT p (move y i t)).2.1 = (Xpl L2 L3 LT p y).2.1) ∨
          ((Xpl L2 L3 LT p (move y i t)).1 = (Xpl L2 L3 LT p y).1 ∧
            (Xpl L2 L3 LT p (move y i t)).2.1 =
              (Xpl L2 L3 LT p y).2.1 + s * scaleOf L2 L3 i * t)) := by
  obtain ⟨F, a, b, c, par⟩ := p
  cases F <;> simp only [Own] at hi <;> rcases hi with rfl | rfl
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inl ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inr ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inl ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inr ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inl ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, -1, Or.inr rfl, Or.inr ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inr ⟨by xsimp, by xsimp⟩⟩
  · refine ⟨by xsimp, 1, Or.inl rfl, Or.inl ⟨by xsimp, by xsimp⟩⟩


/-- **D3 (exact), tangent moves.** Moving a base coordinate `i` that is *not* own for the
family of `p` lemmas both base components of `X_p` unchanged and moves the third one by at most
`L_T (|X₁|/L₂ + |X₂|/L₃) |t|` (the drift `dX⁶/dt = −2m̃ X⁵` of the frame formula
`e⁶ = dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`, with `2m̃ = L_T/(L₂L₃)`).

Proof: by cases on `p.F` and `i` (8 cases); the third component changes by exactly
`± L_T t X_j / L_j` for one `j` (e.g. `σ`, `y²`: `−L_T t (y⁵ − b) = −L_T t X₂/L₃`; `σθ₁`, `y³`:
`L_T t X₁/L₂`; `σθ₁`, `y⁴`: `L_T t X₂/L₃`), by `simp` + `ring`; then `abs_mul`, `div` bounds. -/
theorem Xpl_move_tangent {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (p : PlaneIdx)
    {i : Fin 6} (hbase : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (hi : ¬ Own p.F i) (y : H) (t : ℝ) :
    (Xpl L2 L3 LT p (move y i t)).1 = (Xpl L2 L3 LT p y).1 ∧
      (Xpl L2 L3 LT p (move y i t)).2.1 = (Xpl L2 L3 LT p y).2.1 ∧
      |(Xpl L2 L3 LT p (move y i t)).2.2 - (Xpl L2 L3 LT p y).2.2| ≤
        LT * (|(Xpl L2 L3 LT p y).1| / L2 + |(Xpl L2 L3 LT p y).2.1| / L3) * |t| := by
  obtain ⟨F, a, b, c, par⟩ := p
  have e1 : L2 ≠ 0 := h2.ne'
  have e3 : L3 ≠ 0 := h3.ne'
  cases F <;> rcases hbase with rfl | rfl | rfl | rfl <;> simp only [Own] at hi <;> try (exfalso; revert hi; decide)
  · refine ⟨by xsimp, by xsimp, drift2 h2 h3 hT (-1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift1 h2 h3 hT (-1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift2 h2 h3 hT (1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift1 h2 h3 hT (1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift1 h2 h3 hT (1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift2 h2 h3 hT (1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift2 h2 h3 hT (-1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring
  · refine ⟨by xsimp, by xsimp, drift1 h2 h3 hT (1) (by norm_num) ?_⟩
    simp only [Xpl_eq, PhiInv, id, Phi3inv, Phi1inv, Phi2inv, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5, mv_y6]
    simp (config := {decide := true}) only [if_true, if_false, Fin.reduceEq, Fin.isValue]
    field_simp
    ring

/-- Left multiplication by a constant preserves continuity of maps into `H`. -/
theorem continuous_const_mul' (g : H) {X : Type*} [TopologicalSpace X] {f : X → H}
    (hf : Continuous f) : Continuous fun x => g * f x := by
  have c1 : Continuous fun x => (f x).y1 := continuous_y1.comp hf
  have c2 : Continuous fun x => (f x).y2 := continuous_y2.comp hf
  have c3 : Continuous fun x => (f x).y3 := continuous_y3.comp hf
  have c4 : Continuous fun x => (f x).y4 := continuous_y4.comp hf
  have c5 : Continuous fun x => (f x).y5 := continuous_y5.comp hf
  have c6 : Continuous fun x => (f x).y6 := continuous_y6.comp hf
  apply continuous_of_coords' <;> simp only [H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> fun_prop

/-- Each `Phi F` is continuous. -/
theorem continuous_Phi (F : Fam) : Continuous (Phi F : H → H) := by
  have c1 := continuous_y1; have c2 := continuous_y2; have c3 := continuous_y3
  have c4 := continuous_y4; have c5 := continuous_y5; have c6 := continuous_y6
  cases F
  · exact continuous_id
  · apply continuous_of_coords' <;> simp only [Phi, Phi3_apply] <;> fun_prop
  · apply continuous_of_coords' <;> simp only [Phi, Phi1_apply] <;> fun_prop
  · apply continuous_of_coords' <;> simp only [Phi, Phi2_apply] <;> fun_prop

/-- **D3′ (radial move inside a tube).** If `0 < r_p(y) ≤ ρ`, there is a continuous path
from `y` along which `r_p` increases monotonically from `r_p(y)` to `ρ`.

Proof: with `z = g⁻¹ Φ_F⁻¹ y` (`g = (0,0,0,a,b,c)`), `n = (z¹,z²,z³)` and `x = (z⁴,z⁵,z⁶−z²z⁵−z³z⁴)`
(`Nil.transvEquiv`, `XP_transvEquiv`), put `γ(s) = Φ_F(g · transvEquiv(n, λ(s)·x))` with
`λ(s) = 1 + s(ρ/r_p(y) − 1)`; then `Xpl p (γ s) = λ(s)·Xpl p y` (`XP_transvEquiv`, `Phi`
inverse), so `rPlane p (γ s) = λ(s) r_p(y)`. Continuity: polynomial in `s` (`continuous_toE6`,
`HSmooth`), `Path` from `Path.mk` / `ContinuousMap`. -/
theorem exists_radial_path {L2 L3 LT : ℝ} (p : PlaneIdx) (y : H)
    (hpos : 0 < rPlane L2 L3 LT p y) {ρ : ℝ} (hρ : rPlane L2 L3 LT p y ≤ ρ) :
    ∃ γ' : C(unitInterval, H), γ' 0 = y ∧
      rPlane L2 L3 LT p (γ' 1) = ρ ∧ ∀ s, rPlane L2 L3 LT p y ≤ rPlane L2 L3 LT p (γ' s) ∧
        rPlane L2 L3 LT p (γ' s) ≤ ρ := by
  set r := rPlane L2 L3 LT p y with hr
  set g : H := ⟨0, 0, 0, p.a, p.b, p.c⟩ with hg
  set w : H := g⁻¹ * (Phi p.F)⁻¹ y with hw
  let lam : ℝ → ℝ := fun s => 1 + s * (ρ / r - 1)
  let W : ℝ → H := fun l => ⟨w.y1, w.y2, w.y3, l * w.y4, l * w.y5, l * w.y6⟩
  let γ : ℝ → H := fun s => Phi p.F (g * W (lam s))
  have hW : Continuous fun s : ℝ => W (lam s) := by
    apply continuous_of_coords' <;> simp only [W, lam] <;> fun_prop
  have hXy : Xpl L2 L3 LT p y = XP L2 L3 LT w := rfl
  have hX : ∀ l, Xpl L2 L3 LT p (Phi p.F (g * W l)) =
      (l * (Xpl L2 L3 LT p y).1, l * (Xpl L2 L3 LT p y).2.1, l * (Xpl L2 L3 LT p y).2.2) := by
    intro l
    show XP L2 L3 LT (g⁻¹ * (Phi p.F)⁻¹ (Phi p.F (g * W l))) = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, inv_mul_cancel_left, hXy]
    simp only [XP, W]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hrp : ∀ l : ℝ, 0 ≤ l → rPlane L2 L3 LT p (Phi p.F (g * W l)) = l * r := by
    intro l hl
    have hr' : r = Real.sqrt ((Xpl L2 L3 LT p y).1 ^ 2 + (Xpl L2 L3 LT p y).2.1 ^ 2 + (Xpl L2 L3 LT p y).2.2 ^ 2) := rfl
    unfold rPlane
    rw [hX, hr']
    simp only []
    rw [show (l * (Xpl L2 L3 LT p y).1) ^ 2 + (l * (Xpl L2 L3 LT p y).2.1) ^ 2 + (l * (Xpl L2 L3 LT p y).2.2) ^ 2
      = l ^ 2 * ((Xpl L2 L3 LT p y).1 ^ 2 + (Xpl L2 L3 LT p y).2.1 ^ 2 + (Xpl L2 L3 LT p y).2.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl]
  have hratio : 1 ≤ ρ / r := by rw [le_div_iff₀ hpos]; linarith
  have hlam : ∀ s : ℝ, 0 ≤ s → 1 ≤ lam s := by
    intro s hs; simp only [lam]; nlinarith
  have hlr : ∀ s : ℝ, lam s * r = r + s * (ρ - r) := by
    intro s; simp only [lam]; field_simp
  have hcont : Continuous γ := (continuous_Phi p.F).comp (continuous_const_mul' g hW)
  refine ⟨⟨fun s => γ s, hcont.comp continuous_subtypeVal⟩, ?_, ?_, fun s => ?_⟩
  · show γ ((0 : unitInterval) : ℝ) = y
    have h1 : W (lam 0) = w := by ext <;> simp [W, lam]
    have h2 : g * w = (Phi p.F)⁻¹ y := by rw [hw, mul_inv_cancel_left]
    simp only [γ, Set.Icc.coe_zero, h1, h2]
    exact (Phi p.F).apply_symm_apply y
  · show rPlane L2 L3 LT p (γ ((1 : unitInterval) : ℝ)) = ρ
    simp only [γ, Set.Icc.coe_one]
    rw [hrp _ (by have := hlam 1 zero_le_one; linarith), hlr]; ring
  · show r ≤ rPlane L2 L3 LT p (γ (s : ℝ)) ∧ rPlane L2 L3 LT p (γ (s : ℝ)) ≤ ρ
    simp only [γ]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    rw [hrp _ (by have := hlam _ hs0; linarith), hlr]
    constructor <;> nlinarith


/-- three-component invariant -/
def Gt (B c x1 x2 x3 : ℝ) : Prop := B ≤ |x1| ∨ B ≤ |x2| ∨ (|x1| < B ∧ |x2| < B ∧ c ≤ |x3|)

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem Gt_mono {B c c' x1 x2 x3 : ℝ} (h : c' ≤ c) (hG : Gt B c x1 x2 x3) : Gt B c' x1 x2 x3 := by
  rcases hG with h1 | h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨h1, h2, by linarith⟩)

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem Gt_swap {B c x1 x2 x3 : ℝ} (hG : Gt B c x1 x2 x3) : Gt B c x2 x1 x3 := by
  rcases hG with h1 | h1 | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h1
  · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem Gt_own {B c δ K x1 x2 x3 x1' : ℝ} (hδ : 0 ≤ δ) (hK : B ≤ K) (hx : min |x1| K ≤ |x1'|)
    (hG : Gt B c x1 x2 x3) : Gt B (c - δ) x1' x2 x3 := by
  rcases hG with h1 | h1 | ⟨h1, h2, h3⟩
  · exact Or.inl (le_trans (le_min h1 hK) hx)
  · exact Or.inr (Or.inl h1)
  · by_cases hb : B ≤ |x1'|
    · exact Or.inl hb
    · exact Or.inr (Or.inr ⟨not_le.1 hb, h2, by linarith⟩)

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem Gt_tan {LT L2 L3 c x1 x2 x3 x3' τ : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (hτ : τ ≤ 1 / 2) (hτ0 : 0 ≤ τ)
    (hd : |x3' - x3| ≤ LT * (|x1| / L2 + |x2| / L3) * τ)
    (hG : Gt (LT / 16) c x1 x2 x3) : Gt (LT / 16) (c - LT / 64) x1 x2 x3' := by
  rcases hG with h1 | h1 | ⟨h1, h2', h3'⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · right; right
    refine ⟨h1, h2', ?_⟩
    have hL2 : 0 < L2 := by linarith
    have hL3 : 0 < L3 := by linarith
    have a1 : |x1| / L2 ≤ 1 / 64 := by
      rw [div_le_iff₀ hL2]; linarith
    have a2 : |x2| / L3 ≤ 1 / 64 := by
      rw [div_le_iff₀ hL3]; linarith
    have : LT * (|x1| / L2 + |x2| / L3) * τ ≤ LT * (1 / 32) * (1 / 2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hT.le) hτ (hτ0) (by positivity)
    have h4 := abs_sub_abs_le_abs_sub x3 x3'
    rw [abs_sub_comm] at h4
    linarith

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem Gt_final {B c x1 x2 x3 : ℝ} (hBc : B ≤ c) (hG : Gt B c x1 x2 x3) :
    B ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  rcases hG with h1 | h1 | ⟨h1, h2, h3⟩
  · exact h1.trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg x2, sq_nonneg x3]))
  · exact h1.trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg x1, sq_nonneg x3]))
  · exact (hBc.trans h3).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg x1, sq_nonneg x2]))

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem Gt_init {LT x1 x2 x3 : ℝ} (hT : 0 < LT) (h : LT / 5 ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) :
    Gt (LT / 16) (17 * LT / 100) x1 x2 x3 := by
  by_contra hc
  simp only [Gt, not_or, not_le, not_and] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have h3 := h3 h1 h2
  have e := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt (by positivity)] at e
  have q1 : x1 ^ 2 < (LT / 16) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  have q2 : x2 ^ 2 < (LT / 16) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
  have q3 : x3 ^ 2 < (17 * LT / 100) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h3 (abs_nonneg _) two_ne_zero
  nlinarith [sq_nonneg LT, mul_pos hT hT]

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem own_real {w0 w1 s : ℝ} (hd : |w0 - w1| ≤ 1 / 2) (hw : 1 / 2 ≤ w1 ∨ w1 ≤ -1 / 2)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : min |w0| (1 / 2) ≤ |(1 - s) * w0 + s * w1| := by
  obtain ⟨hs0, hs1⟩ := hs
  rw [abs_le] at hd
  rcases hw with hw | hw
  · have hw0 : 0 ≤ w0 := by linarith [hd.1, hd.2]
    have m0 : min |w0| (1 / 2) ≤ w0 := by
      exact (min_le_left _ _).trans (abs_of_nonneg hw0).le
    have m1 : min |w0| (1 / 2) ≤ w1 := (min_le_right _ _).trans hw
    have := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 m0)
    have := mul_nonneg hs0 (sub_nonneg.2 m1)
    exact le_trans (by nlinarith) (le_abs_self _)
  · have hw0 : w0 ≤ 0 := by linarith [hd.1, hd.2]
    have m0 : min |w0| (1 / 2) ≤ -w0 := by
      exact (min_le_left _ _).trans (abs_of_nonpos hw0).le
    have m1 : min |w0| (1 / 2) ≤ -w1 := (min_le_right _ _).trans (by linarith)
    have := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 m0)
    have := mul_nonneg hs0 (sub_nonneg.2 m1)
    exact le_trans (by nlinarith) (neg_le_abs _)

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem half_odd {w : ℝ} (h : ∃ k : ℤ, w = k + 1 / 2) : 1 / 2 ≤ w ∨ w ≤ -1 / 2 := by
  obtain ⟨k, rfl⟩ := h
  rcases le_or_gt 0 k with hk | hk
  · left; have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · right; have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith

/-- Own-coordinate lower bound along a midpoint move. -/
theorem own_bound {σ a t s : ℝ} {n m : ℤ} (hσ : σ = 1 ∨ σ = -1) (hm : a + t = m + 1 / 2)
    (ht : |t| ≤ 1 / 2) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    min |σ * a - n| (1 / 2) ≤ |σ * (a + s * t) - n| := by
  have h := own_real (w0 := σ * a - n) (w1 := σ * (a + t) - n) (s := s) ?_ ?_ hs
  · have e : (1 - s) * (σ * a - n) + s * (σ * (a + t) - n) = σ * (a + s * t) - n := by ring
    rwa [e] at h
  · have : σ * a - n - (σ * (a + t) - n) = -(σ * t) := by ring
    rw [this, abs_neg, abs_mul]
    rcases hσ with rfl | rfl <;> simpa using ht
  · apply half_odd
    rcases hσ with rfl | rfl
    · exact ⟨m - n, by push_cast; linarith⟩
    · exact ⟨-m - n - 1, by push_cast; linarith⟩

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem scale_min {L w0 w' : ℝ} (hL : 0 < L) (b : min |w0| (1 / 2) ≤ |w'|) :
    min |L * w0| (L / 2) ≤ |L * w'| := by
  rw [abs_mul, abs_mul, abs_of_pos hL]
  have e : min (L * |w0|) (L / 2) = L * min |w0| (1 / 2) := by
    rw [mul_min_of_nonneg _ _ hL.le]; congr 1; ring
  rw [e]; exact mul_le_mul_of_nonneg_left b hL.le

/-- the invariant at a point -/
def GP (L2 L3 LT : ℝ) (p : PlaneIdx) (c : ℝ) (z : H) : Prop :=
  Gt (LT / 16) c (Xpl L2 L3 LT p z).1 (Xpl L2 L3 LT p z).2.1 (Xpl L2 L3 LT p z).2.2

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem G_step {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3) (p : PlaneIdx)
    (z : H) (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (t : ℝ) (ht : |t| ≤ 1 / 2)
    (hmid : ∃ m : ℤ, bc i z + t = m + 1 / 2) (c : ℝ) (hG : GP L2 L3 LT p c z) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : GP L2 L3 LT p (c - LT / 64) (move z i (s * t)) := by
  have hL2 : 0 < L2 := by linarith
  have hL3 : 0 < L3 := by linarith
  have hst : |s * t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hs.1]; nlinarith [abs_nonneg t, hs.1, hs.2]
  obtain ⟨u, v, σ1, σ2, n1, n2, hu, hv, hs1, hs2, hown, hX⟩ := Xpl_base L2 L3 LT p
  obtain ⟨m, hm⟩ := hmid
  by_cases hO : Own p.F i
  · have h3eq := (Xpl_move_own (L2 := L2) (L3 := L3) (LT := LT) p hO z (s * t)).1
    have huv : u ≠ v := by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    have hu' : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by rcases hu with h | h <;> simp [h]
    have hv' : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by rcases hv with h | h <;> simp [h]
    unfold GP
    rw [h3eq]
    rcases (hown i).1 hO with h | h
    · rw [h] at hm
      have e1 := (hX (move z i (s * t))).1
      have e2 := (hX (move z i (s * t))).2
      rw [bc_move u i hu', if_pos h] at e1
      rw [bc_move v i hv', if_neg (by rw [h]; exact huv), add_zero] at e2
      have b := own_bound (σ := σ1) (a := bc u z) (t := t) (s := s) (n := n1) (m := m) hs1 hm ht hs
      have x1 := (hX z).1
      have x2 := (hX z).2
      rw [e1, e2, ← x2]
      refine Gt_own (K := L2 / 2) (by positivity) (by linarith) ?_ hG
      rw [x1]; exact scale_min hL2 b
    · rw [h] at hm
      have e1 := (hX (move z i (s * t))).1
      have e2 := (hX (move z i (s * t))).2
      rw [bc_move u i hu', if_neg (by rw [h]; exact huv.symm), add_zero] at e1
      rw [bc_move v i hv', if_pos h] at e2
      have b := own_bound (σ := σ2) (a := bc v z) (t := t) (s := s) (n := n2) (m := m) hs2 hm ht hs
      have x1 := (hX z).1
      have x2 := (hX z).2
      rw [e1, e2, ← x1]
      have hG' := Gt_swap hG
      apply Gt_swap
      refine Gt_own (K := L3 / 2) (by positivity) (by linarith) ?_ hG'
      rw [x2]; exact scale_min hL3 b
  · obtain ⟨a1, a2, a3⟩ := Xpl_move_tangent hL2 hL3 hT p hi hO z (s * t)
    unfold GP
    rw [a1, a2]
    exact Gt_tan hT h2 h3 hst (abs_nonneg _) a3 hG

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem bc_move_ne {j i : Fin 6} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) (hne : i ≠ j) (y : H) (t : ℝ) :
    bc j (move y i t) = bc j y := by
  rw [bc_move j i hj, if_neg hne, add_zero]

/-- the move to the middle of the current unit interval -/
noncomputable def tm (u : ℝ) : ℝ := (⌊u⌋ : ℝ) + 1 / 2 - u

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem tm_abs (u : ℝ) : |tm u| ≤ 1 / 2 := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  rw [abs_le]; unfold tm; constructor <;> linarith

/-- Auxiliary lemma for `escape_to_grid` (invariant `Gt`/`GP`, own and tangent steps). -/
theorem good_mid (u : ℝ) : Good ((⌊u⌋ : ℝ) + 1 / 2) := by
  intro m
  have : |(⌊u⌋ : ℝ) + 1 / 2 - m| ≥ 1 / 2 := by
    have h := half_odd (w := (⌊u⌋ : ℝ) + 1 / 2 - m) ⟨⌊u⌋ - m, by push_cast; ring⟩
    rcases h with h | h
    · rw [ge_iff_le, abs_of_nonneg (by linarith)]; exact h
    · rw [ge_iff_le, abs_of_nonpos (by linarith)]; linarith
  linarith



/-- **D4: escape to the grid.** If `4L_T ≤ L₂, L₃` and `r(y) ≥ L_T/5`, then four base
moves of size `≤ 1/2` (one per base coordinate, in the order `y², y³, y⁴, y⁵`, each moving the
coordinate monotonically to the middle `m + 1/2` of its current interval `[m, m+1]`) end on the grid
and keep `r ≥ L_T/16` throughout.

Proof (with the constants of the module docstring): for a plane `p` write
`X = Xpl p`. Own moves (`Xpl_move_own`): one base component moves monotonically within
`[m, m+1]·scale` away from the nearer endpoint, so `|component| ≥ min(initial, L/2)` (bad residues of
own coordinates are integers); the third component is unchanged. Tangent moves
(`Xpl_move_tangent`): base components fixed, drift `≤ L_T(|X₁|/L₂ + |X₂|/L₃)/2`. If
`|X_base| ≥ L_T/16` at some time it stays `≥ L_T/16` (own moves do not decrease it below
`min(·, L/2)`), so `r_p ≥ L_T/16`. Otherwise each tangent move drifts `≤ L_T/128` (as
`|X_j|/L_j ≤ 1/64`), at most two tangent moves per family, and initially
`|X₃| ≥ √((L_T/5)² − (L_T/16)²) ≥ 0.19 L_T`, so `|X₃| ≥ 0.17 L_T` throughout. Take the infimum
over `p` (`rmin`, `le_ciInf`, `bddBelow_rPlane`). -/
theorem escape_to_grid {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3) (y : H)
    (hy : LT / 5 ≤ rmin L2 L3 LT y) :
    ∃ ms : List (Fin 6 × ℝ), ms.length ≤ 4 ∧ (∀ m ∈ ms, |m.2| ≤ 1 / 2) ∧
      AllGood (runMoves y ms) ∧ MovesStayIn {z | LT / 16 ≤ rmin L2 L3 LT z} y ms := by
  obtain ⟨z1, hz1⟩ : ∃ z, z = move y 1 (tm (bc 1 y)) := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z, z = move z1 2 (tm (bc 2 y)) := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ z, z = move z2 3 (tm (bc 3 y)) := ⟨_, rfl⟩
  obtain ⟨z4, hz4⟩ : ∃ z, z = move z3 4 (tm (bc 4 y)) := ⟨_, rfl⟩
  have b2 : bc 2 z1 = bc 2 y := by rw [hz1, bc_move_ne (by simp) (by decide)]
  have b3 : bc 3 z2 = bc 3 y := by
    rw [hz2, bc_move_ne (by simp) (by decide), hz1, bc_move_ne (by simp) (by decide)]
  have b4 : bc 4 z3 = bc 4 y := by
    rw [hz3, bc_move_ne (by simp) (by decide), hz2, bc_move_ne (by simp) (by decide), hz1,
      bc_move_ne (by simp) (by decide)]
  have stepK : ∀ (p : PlaneIdx) (z : H) (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) (c : ℝ),
      GP L2 L3 LT p c z → bc i z = bc i y →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, GP L2 L3 LT p (c - LT / 64) (move z i (s * tm (bc i y))) := by
    intro p z i hi c hG hb s hs
    refine G_step hT h2 h3 p z i hi _ (tm_abs _) ⟨⌊bc i y⌋, ?_⟩ c hG s hs
    rw [hb]; unfold tm; ring
  have end1 : ∀ (p : PlaneIdx) (z : H) (i : Fin 6) (c : ℝ) (t : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, GP L2 L3 LT p c (move z i (s * t))) → GP L2 L3 LT p c (move z i t) := by
    intro p z i c t h
    simpa using h 1 ⟨zero_le_one, le_rfl⟩
  have hp0 : ∀ p : PlaneIdx, GP L2 L3 LT p (17 * LT / 100) y := fun p =>
    Gt_init hT (hy.trans (rmin_le_rPlane L2 L3 LT p y))
  have P1 : ∀ p : PlaneIdx, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      GP L2 L3 LT p (17 * LT / 100 - LT / 64) (move y 1 (s * tm (bc 1 y))) :=
    fun p => stepK p y 1 (by simp) _ (hp0 p) rfl
  have E1 : ∀ p : PlaneIdx, GP L2 L3 LT p (17 * LT / 100 - LT / 64) z1 := fun p => by
    rw [hz1]; exact end1 p y 1 _ _ (P1 p)
  have P2 : ∀ p : PlaneIdx, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      GP L2 L3 LT p (17 * LT / 100 - LT / 64 - LT / 64) (move z1 2 (s * tm (bc 2 y))) :=
    fun p => stepK p z1 2 (by simp) _ (E1 p) b2
  have E2 : ∀ p : PlaneIdx, GP L2 L3 LT p (17 * LT / 100 - LT / 64 - LT / 64) z2 := fun p => by
    rw [hz2]; exact end1 p z1 2 _ _ (P2 p)
  have P3 : ∀ p : PlaneIdx, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      GP L2 L3 LT p (17 * LT / 100 - LT / 64 - LT / 64 - LT / 64) (move z2 3 (s * tm (bc 3 y))) :=
    fun p => stepK p z2 3 (by simp) _ (E2 p) b3
  have E3 : ∀ p : PlaneIdx, GP L2 L3 LT p (17 * LT / 100 - LT / 64 - LT / 64 - LT / 64) z3 := fun p => by
    rw [hz3]; exact end1 p z2 3 _ _ (P3 p)
  have P4 : ∀ p : PlaneIdx, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      GP L2 L3 LT p (17 * LT / 100 - LT / 64 - LT / 64 - LT / 64 - LT / 64) (move z3 4 (s * tm (bc 4 y))) :=
    fun p => stepK p z3 4 (by simp) _ (E3 p) b4
  -- the endpoint is on the grid
  have f1 : bc 1 z4 = ⌊bc 1 y⌋ + 1 / 2 := by
    rw [hz4, bc_move_ne (by simp) (by decide), hz3, bc_move_ne (by simp) (by decide), hz2,
      bc_move_ne (by simp) (by decide), hz1, bc_move 1 1 (by simp), if_pos rfl]; unfold tm; ring
  have f2 : bc 2 z4 = ⌊bc 2 y⌋ + 1 / 2 := by
    rw [hz4, bc_move_ne (by simp) (by decide), hz3, bc_move_ne (by simp) (by decide), hz2,
      bc_move 2 2 (by simp), if_pos rfl, b2]; unfold tm; ring
  have f3 : bc 3 z4 = ⌊bc 3 y⌋ + 1 / 2 := by
    rw [hz4, bc_move_ne (by simp) (by decide), hz3, bc_move 3 3 (by simp), if_pos rfl, b3]
    unfold tm; ring
  have f4 : bc 4 z4 = ⌊bc 4 y⌋ + 1 / 2 := by
    rw [hz4, bc_move 4 4 (by simp), if_pos rfl, b4]; unfold tm; ring
  refine ⟨[(1, tm (bc 1 y)), (2, tm (bc 2 y)), (3, tm (bc 3 y)), (4, tm (bc 4 y))], by simp, ?_, ?_, ?_⟩
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact tm_abs _
  · simp only [runMoves_cons, runMoves_nil]
    rw [← hz1, ← hz2, ← hz3, ← hz4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := good_mid (bc 1 y); rw [← f1] at this; simpa [bc] using this
    · have := good_mid (bc 2 y); rw [← f2] at this; simpa [bc] using this
    · have := good_mid (bc 3 y); rw [← f3] at this; simpa [bc] using this
    · have := good_mid (bc 4 y); rw [← f4] at this; simpa [bc] using this
  · simp only [MovesStayIn_cons_iff, MovesStayIn_nil, and_true]
    rw [← hz1, ← hz2, ← hz3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro s hs <;> show LT / 16 ≤ rmin L2 L3 LT _ <;> refine le_ciInf fun p => ?_
    · exact Gt_final (by linarith) (P1 p s hs)
    · exact Gt_final (by linarith) (P2 p s hs)
    · exact Gt_final (by linarith) (P3 p s hs)
    · exact Gt_final (by linarith) (P4 p s hs)


/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem rPlane_ge_of_good_except {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (i : Fin 6) {z : H}
    (hz : ∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → j ≠ i → Good (bc j z)) (p : PlaneIdx) :
    min L2 L3 / 4 ≤ rPlane L2 L3 LT p z := by
  obtain ⟨u, v, σ1, σ2, n1, n2, hu, hv, hs1, hs2, hown, hX⟩ := Xpl_base L2 L3 LT p
  have hu' : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by rcases hu with h | h <;> simp [h]
  have hv' : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by rcases hv with h | h <;> simp [h]
  by_cases hui : u = i
  · have hvi : v ≠ i := by
      rintro rfl; rcases hu with h | h <;> rcases hv with h' | h' <;> simp_all
    have hg := good_sigma (hz v hv' hvi) hs2 n2
    have h1 := (rPlane_ge_base L2 L3 LT p z).2
    rw [(hX z).2, abs_mul, abs_of_pos h3] at h1
    nlinarith [min_le_right L2 L3, abs_nonneg (σ2 * bc v z - n2)]
  · have hg := good_sigma (hz u hu' hui) hs1 n1
    have h1 := (rPlane_ge_base L2 L3 LT p z).1
    rw [(hX z).1, abs_mul, abs_of_pos h2] at h1
    nlinarith [min_le_left L2 L3, abs_nonneg (σ1 * bc u z - n1)]

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem rmin_ge_of_good_except {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (i : Fin 6) {z : H}
    (hz : ∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → j ≠ i → Good (bc j z)) :
    min L2 L3 / 4 ≤ rmin L2 L3 LT z :=
  le_ciInf fun p => rPlane_ge_of_good_except h2 h3 i hz p

/-- Auxiliary lemma for the move lists (see the lemmas below). -/
theorem rmin_ge_of_allGood {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) {z : H} (hz : AllGood z) :
    min L2 L3 / 4 ≤ rmin L2 L3 LT z :=
  rmin_ge_of_good_except h2 h3 0 (fun j hj _ => good_bc hz hj)



/-- **D5: the grid is joined by moves.** Two grid points are joined by four base moves
(`y², …, y⁵` set to the target values, one at a time) followed by two central moves (`y¹`, `y⁶`),
all over the region `r ≥ min(L₂,L₃)/4`.

Proof: during the move of coordinate `i` the other three base coordinates are good, so for every
family one of its two own coordinates is good and fixed: `allGood_rPlane_ge`'s argument (one base
component of `X_p` is `L·(±y^j − integer)` with `y^j` good) applies; central moves do not change the
base coordinates. The last two moves are `t₁ = y'¹ − z¹`, `t₆ = y'⁶ − z⁶` for the point `z` reached. -/
theorem grid_moves {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) {y y' : H} (hy : AllGood y)
    (hy' : AllGood y') :
    ∃ ms : List (Fin 6 × ℝ), ms.length = 6 ∧ runMoves y ms = y' ∧
      MovesStayIn {z | min L2 L3 / 4 ≤ rmin L2 L3 LT z} y ms := by
  obtain ⟨z4, hz4⟩ : ∃ z, z = move (move (move (move y 1 (y'.y2 - y.y2)) 2 (y'.y3 - y.y3)) 3 (y'.y4 - y.y4)) 4 (y'.y5 - y.y5) := ⟨_, rfl⟩
  obtain ⟨z5, hz5⟩ : ∃ z, z = move z4 0 (y'.y1 - z4.y1) := ⟨_, rfl⟩
  have f2 : z4.y2 = y'.y2 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have f3 : z4.y3 = y'.y3 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have f4 : z4.y4 = y'.y4 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have f5 : z4.y5 = y'.y5 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have g2 : z5.y2 = y'.y2 := by simp [hz5, mv_y2, f2]
  have g3 : z5.y3 = y'.y3 := by simp [hz5, mv_y3, f3]
  have g4 : z5.y4 = y'.y4 := by simp [hz5, mv_y4, f4]
  have g5 : z5.y5 = y'.y5 := by simp [hz5, mv_y5, f5]
  have g1 : z5.y1 = y'.y1 := by simp [hz5, mv_y1]
  have c4 : ∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → Good (bc j z4) := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [bc, f2, f3, f4, f5] <;>
      first | exact hy'.1 | exact hy'.2.1 | exact hy'.2.2.1 | exact hy'.2.2.2
  have c5 : ∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → Good (bc j z5) := by
    intro j hj
    rw [hz5, bc_move j 0 hj]
    rcases hj with rfl | rfl | rfl | rfl <;> simpa using c4 _ (by simp)
  refine ⟨[(1, y'.y2 - y.y2), (2, y'.y3 - y.y3), (3, y'.y4 - y.y4), (4, y'.y5 - y.y5),
    (0, y'.y1 - z4.y1), (5, y'.y6 - z5.y6)], rfl, ?_, ?_⟩
  · simp only [runMoves_cons, runMoves_nil]
    rw [← hz4, ← hz5]
    ext
    · simp [mv_y1, g1]
    · simp [mv_y2, g2]
    · simp [mv_y3, g3]
    · simp [mv_y4, g4]
    · simp [mv_y5, g5]
    · simp [mv_y6]
  · simp only [MovesStayIn_cons_iff, MovesStayIn_nil, and_true]
    rw [← hz4, ← hz5]
    have hS : ∀ (i : Fin 6) (w : H), (∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → j ≠ i → Good (bc j w)) →
        w ∈ {z | min L2 L3 / 4 ≤ rmin L2 L3 LT z} := fun i w hw => rmin_ge_of_good_except h2 h3 i hw
    refine ⟨fun s hs => hS 1 _ ?_, fun s hs => hS 2 _ ?_, fun s hs => hS 3 _ ?_, fun s hs => hS 4 _ ?_,
      fun s hs => hS 0 _ ?_, fun s hs => hS 5 _ ?_⟩ <;> intro j hj hne <;>
      rw [bc_move j _ hj, if_neg (Ne.symm hne), add_zero]
    all_goals first | exact c4 j hj | exact c5 j hj | skip
    all_goals
      rcases hj with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (simp [bc, mv_y2, mv_y3, mv_y4, mv_y5]
           first | exact hy.1 | exact hy.2.1 | exact hy.2.2.1 | exact hy.2.2.2
                 | exact hy'.1 | exact hy'.2.1 | exact hy'.2.2.1 | exact hy'.2.2.2)


/-- A move list that stays in `S` joins its endpoints in `S`
(concatenate the segments `s ↦ move z i (s t)`, `continuous_move`, `JoinedIn.trans`, induction on
the list). -/
theorem joinedIn_of_movesStayIn {S : Set H} {y : H} {ms : List (Fin 6 × ℝ)} (hy : y ∈ S)
    (h : MovesStayIn S y ms) : JoinedIn S y (runMoves y ms) := by
  induction ms generalizing y with
  | nil => exact JoinedIn.refl hy
  | cons m ms ih =>
    rw [MovesStayIn_cons_iff] at h
    have h1 := joinedIn_move (S := S) m.1 m.2 h.1
    have hmem : move y m.1 m.2 ∈ S := by simpa using h.1 1 ⟨zero_le_one, le_rfl⟩
    exact h1.trans (ih hmem h.2)


/-- `1/2` is good. -/
theorem good_half : Good (1 / 2 : ℝ) := by
  intro m
  rcases le_or_gt m 0 with h | h
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- **Corollary for L3 (`Construction.bulk_connected`).** For `4L_T ≤ L₂, L₃` and `0 ≤ R < L_T/16`
the region `{y ∈ H : r(y) > R}` is path connected (and nonempty).

Proof plan (assembly of D2–D5): the point `(0, ½, ½, ½, ½, 0)` is on the grid, so has
`r ≥ min(L₂,L₃)/4 ≥ L_T > R` (`allGood_rPlane_ge`). Every `y` with `r(y) > R` is joined in the
region to a point with `r ≥ L_T/5`: if `r(y) < L_T/5` pick `p` with `r_p(y) < L_T/5`
(`ciInf_lt_iff`), apply `exists_radial_path` up to `ρ = L_T/5`; along it `r_p < L_T/4`, so every
other plane has `r_q ≥ L_T/4` (`tubes_disjoint`) and `r ≥ min(r_p(y), L_T/4) ≥ r(y) > R`. Then
`escape_to_grid` (region `r ≥ L_T/16 > R`) and `grid_moves` to the base point, with
`joinedIn_of_movesStayIn`, `JoinedIn.mono`, `JoinedIn.trans`, `JoinedIn.symm`. -/
theorem isPathConnected_rmin_gt {L2 L3 LT R : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2)
    (h3 : 4 * LT ≤ L3) (hR : R < LT / 16) :
    IsPathConnected {y : H | R < rmin L2 L3 LT y} := by
  have hL2 : 0 < L2 := by linarith
  have hL3 : 0 < L3 := by linarith
  by_cases hR0 : R < 0
  · have hu : {y : H | R < rmin L2 L3 LT y} = Set.univ :=
      Set.eq_univ_of_forall fun y => lt_of_lt_of_le hR0 (rmin_nonneg L2 L3 LT y)
    rw [hu]
    have := (isPathConnected_univ (X := E6)).image continuous_toE6_symm
    rwa [Set.image_univ, toE6.symm.range_eq_univ] at this
  · push_neg at hR0
    set S : Set H := {y : H | R < rmin L2 L3 LT y} with hS
    let b0 : H := ⟨0, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0⟩
    have hb0 : AllGood b0 := ⟨good_half, good_half, good_half, good_half⟩
    have hmin : LT ≤ min L2 L3 / 4 := by
      have := le_min h2 h3; linarith
    have hb0S : b0 ∈ S := by
      show R < rmin L2 L3 LT b0
      have := rmin_ge_of_allGood (LT := LT) hL2 hL3 hb0
      linarith
    have key : ∀ y ∈ S, JoinedIn S y b0 := by
      intro y hy
      obtain ⟨y1, hy1, hj1⟩ : ∃ y1, LT / 5 ≤ rmin L2 L3 LT y1 ∧ JoinedIn S y y1 := by
        by_cases h : LT / 5 ≤ rmin L2 L3 LT y
        · exact ⟨y, h, JoinedIn.refl hy⟩
        · push_neg at h
          obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (f := fun p => rPlane L2 L3 LT p y) h
          have hyR : R < rmin L2 L3 LT y := hy
          have hrp0 : 0 < rPlane L2 L3 LT p y :=
            lt_of_le_of_lt hR0 (lt_of_lt_of_le hyR (rmin_le_rPlane L2 L3 LT p y))
          obtain ⟨γ, h0, h1, hs⟩ := exists_radial_path (L2 := L2) (L3 := L3) (LT := LT) p y hrp0
            (ρ := LT / 5) hp.le
          have hother : ∀ s q, q ≠ p → LT / 4 ≤ rPlane L2 L3 LT q (γ s) := by
            intro s q hq
            by_contra hlt
            push_neg at hlt
            exact tubes_disjoint hT h2 h3 (Ne.symm hq) (γ s)
              (lt_of_le_of_lt (hs s).2 (by linarith)) hlt
          have hall : ∀ s, R < rmin L2 L3 LT (γ s) := by
            intro s
            have : min (rPlane L2 L3 LT p y) (LT / 4) ≤ rmin L2 L3 LT (γ s) := by
              refine le_ciInf fun q => ?_
              by_cases hq : q = p
              · subst hq; exact (min_le_left _ _).trans (hs s).1
              · exact (min_le_right _ _).trans (hother s q hq)
            have h5 : R < min (rPlane L2 L3 LT p y) (LT / 4) :=
              lt_min (lt_of_lt_of_le hyR (rmin_le_rPlane L2 L3 LT p y)) (by linarith)
            linarith
          refine ⟨γ 1, ?_, ?_⟩
          · refine le_ciInf fun q => ?_
            by_cases hq : q = p
            · subst hq; exact h1.ge
            · exact (by linarith : LT / 5 ≤ LT / 4).trans (hother 1 q hq)
          · let pa : Path (γ 0) (γ 1) :=
              { toFun := γ, continuous_toFun := γ.continuous, source' := rfl, target' := rfl }
            exact ⟨pa.cast h0.symm rfl, fun s => hall _⟩
      obtain ⟨ms, -, -, hgood, hstay⟩ := escape_to_grid hT h2 h3 y1 hy1
      have hsub : {z : H | LT / 16 ≤ rmin L2 L3 LT z} ⊆ S := fun z hz => by
        show R < rmin L2 L3 LT z; have : LT / 16 ≤ rmin L2 L3 LT z := hz; linarith
      have hy1S : y1 ∈ {z : H | LT / 16 ≤ rmin L2 L3 LT z} := by
        show LT / 16 ≤ rmin L2 L3 LT y1; linarith
      have hj2 : JoinedIn S y1 (runMoves y1 ms) :=
        (joinedIn_of_movesStayIn hy1S hstay).mono hsub
      obtain ⟨ms', -, hrun, hstay'⟩ := grid_moves (LT := LT) hL2 hL3 hgood hb0
      have hsub' : {z : H | min L2 L3 / 4 ≤ rmin L2 L3 LT z} ⊆ S := fun z hz => by
        show R < rmin L2 L3 LT z; have : min L2 L3 / 4 ≤ rmin L2 L3 LT z := hz; linarith
      have hz2S : runMoves y1 ms ∈ {z : H | min L2 L3 / 4 ≤ rmin L2 L3 LT z} := by
        show min L2 L3 / 4 ≤ rmin L2 L3 LT _
        exact rmin_ge_of_allGood hL2 hL3 hgood
      have hj3 : JoinedIn S (runMoves y1 ms) b0 := by
        have := (joinedIn_of_movesStayIn hz2S hstay').mono hsub'
        rwa [hrun] at this
      exact hj1.trans (hj2.trans hj3)
    rw [isPathConnected_iff]
    exact ⟨⟨b0, hb0S⟩, fun x hx y hy => (key x hx).trans (key y hy).symm⟩


end Assembly
end EinsteinSmallDiameter
