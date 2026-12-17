import EinsteinSmallDiameter.Construction.PrequantumLiftAux0
import EinsteinSmallDiameter.Construction.PrequantumPL

/-!
# Helpers for `liftFam_relators` (word-level polygons), part of `PrequantumLift.lean`

The cone `engineL_Loop` over the polygon of the prefix products of a word, the relation `RelW w` (twisted relation
along the polygon of `w`), its composition rule `relW_step` (peeling the last letter, which acts first on a path),
and the polygon identities used there.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- step of the prefix products -/
def engineL_step (g : Equiv.Perm H) (p : Fin 8 × ℤ) : Equiv.Perm H := g * piGen p.1 ^ p.2

/-- cone from `c` over the polygon of the prefix products of `w`, starting at the group element `g`. -/
noncomputable def engineL_Loop (c : H) : Equiv.Perm H → List (Fin 8 × ℤ) → Chain2
  | _, [] => []
  | g, x :: t => (1, c, g ptO, (engineL_step g x) ptO) :: engineL_Loop c (engineL_step g x) t

theorem engineL_foldl_eq (g : Equiv.Perm H) (w : List (Fin 8 × ℤ)) :
    w.foldl engineL_step g = g * evalWord piGen w := by
  induction w generalizing g with
  | nil => simp [evalWord]
  | cons x t ih => 
    rw [List.foldl_cons, ih]
    simp [evalWord, engineL_step, mul_assoc]

theorem engineL_Loop_append_one (c : H) (g : Equiv.Perm H) (w : List (Fin 8 × ℤ)) (x : Fin 8 × ℤ) :
    engineL_Loop c g (w ++ [x]) = engineL_Loop c g w ++
      [(1, c, (g * evalWord piGen w) ptO, (g * evalWord piGen w * piGen x.1 ^ x.2) ptO)] := by
  induction w generalizing g with
  | nil => simp [engineL_Loop, evalWord, engineL_step]
  | cons y t ih =>
    simp only [List.cons_append, engineL_Loop]
    rw [ih]
    simp [evalWord, engineL_step, mul_assoc]

theorem engineL_discChain (j : Fin 30) : discChain j = engineL_Loop ptC2 1 (relWord j) := by
  have key : ∀ (c : H) (w : List (Fin 8 × ℤ)) (g : Equiv.Perm H),
      (((w.scanl engineL_step g).map fun g => g ptO).zip ((w.scanl engineL_step g).map fun g => g ptO).tail).map
        (fun e => ((1:ℤ), (c, e.1, e.2))) = engineL_Loop c g w := by
    intro c w
    induction w with
    | nil => intro g; simp [engineL_Loop, List.scanl]
    | cons x t ih =>
      intro g
      have h1 : (x :: t).scanl engineL_step g = g :: t.scanl engineL_step (engineL_step g x) := List.scanl_cons
      obtain ⟨r, hr⟩ : ∃ r, t.scanl engineL_step (engineL_step g x) = engineL_step g x :: r := by
        cases t <;> simp [List.scanl_nil, List.scanl_cons]
      have := ih (engineL_step g x)
      rw [hr] at this
      rw [h1, hr]
      simp only [List.map_cons, List.zip_cons_cons, List.tail_cons] at this ⊢
      rw [this]
      rfl
  have := key ptC2 (relWord j) 1
  simp only [discChain, discTris, loopPts, List.map_map]
  exact this


open Classical in
theorem engineL_e_self (a x y : H) : engineA_e a a x y = 0 := by
  unfold engineA_e
  split_ifs <;> first | (exfalso; tauto) | norm_num

theorem engineL_Cg_one (o p y q : H) : (engineL_Cg o 1 p y q).SameBd (engineA_C o p y q) := by
  intro x z
  simp only [engineL_Cg, engineA_C, Equiv.Perm.coe_one, id, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil,
    engineL_e_self]
  ring

/-- polygon identity of the step `w ↦ w ++ [x]` of the relator induction. -/
theorem engineL_poly_step (o : H) (g H' : Equiv.Perm H) (p y k q : H) (Lp : Chain2) :
    (((engineL_Cg o g p y k).act H') ++ (Lp ++ engineL_Cg o H' k (g y) q)).SameBd
      (Lp ++ ([(1, o, H' o, (H' * g) o)] ++ engineL_Cg o (H' * g) p y q)) := by
  intro x z
  simp only [engineL_Cg, Chain2.act, List.map_cons, List.map_nil, engineA_edgeCoeff_append,
    List.cons_append, List.nil_append, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil, Equiv.Perm.mul_apply]
  linear_combination engineA_e_swap (H' (g y)) (H' k) x z

theorem engineL_Loop_apex (c c' : H) (w : List (Fin 8 × ℤ)) (g : Equiv.Perm H) (x z : H) :
    (engineL_Loop c g w).edgeCoeff x z - (engineL_Loop c' g w).edgeCoeff x z =
      (engineA_e c (g ptO) x z - engineA_e c ((g * evalWord piGen w) ptO) x z) -
        (engineA_e c' (g ptO) x z - engineA_e c' ((g * evalWord piGen w) ptO) x z) := by
  induction w generalizing g with
  | nil => simp [engineL_Loop, engineA_edgeCoeff_nil, evalWord]
  | cons y t ih =>
    have h := ih (engineL_step g y)
    have e1 : (engineL_step g y * evalWord piGen t) = g * evalWord piGen (y :: t) := by
      simp [evalWord, engineL_step, mul_assoc]
    rw [e1] at h
    simp only [engineL_Loop, engineA_edgeCoeff_cons]
    linear_combination h

theorem engineL_evalWord_append (w : List (Fin 8 × ℤ)) (x : Fin 8 × ℤ) :
    evalWord piGen (w ++ [x]) = evalWord piGen w * piGen x.1 ^ x.2 := by
  simp [evalWord]

theorem engineL_evalWord_mem (w : List (Fin 8 × ℤ)) : evalWord piGen w ∈ Pi := by
  unfold evalWord
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
  exact Subgroup.zpow_mem Pi (piGen_mem x.1) _

namespace EngineAData
variable (D : EngineAData)

/-- The relation `RelW w`: the twisted relation along the polygon of the word `w`. -/
def RelW (w : List (Fin 8 × ℤ)) (z z' : E7) : Prop :=
  toE6.symm (D.base z') = evalWord piGen w (toE6.symm (D.base z)) ∧ ∃ S : Chain2, S.InHcirc ∧
    S.SameBd (engineL_Loop D.o 1 w ++
      engineL_Cg D.o (evalWord piGen w) (D.pt (D.idx z)) (toE6.symm (D.base z)) (D.pt (D.idx z'))) ∧
    ∃ n : ℤ, D.fib z' - D.fib z + plInt D.F S / D.gs = 2 * Real.pi * n

theorem relW_nil (z : E7) : D.RelW [] z z := by
  refine ⟨by simp [evalWord], [], fun T hT => by simp at hT, ?_, 0, by simp [plInt_nil]⟩
  intro x y
  rw [engineA_edgeCoeff_nil]
  have h1 := engineL_Cg_one D.o (D.pt (D.idx z)) (toE6.symm (D.base z)) (D.pt (D.idx z)) x y
  rw [engineA_C_self_closed] at h1
  simpa [engineL_Loop, evalWord, engineA_edgeCoeff_append, engineA_edgeCoeff_nil] using h1.symm

theorem relW_step (hinv : FormPiInvariant D.F) (ho : D.o = ptO) {g : Equiv.Perm H} {w : List (Fin 8 × ℤ)}
    {x : Fin 8 × ℤ} (hgx : piGen x.1 ^ x.2 = g) {z z1 z2 : E7} (h1 : D.RelG g z z1) (h2 : D.RelW w z1 z2) :
    D.RelW (w ++ [x]) z z2 := by
  have hH := engineL_evalWord_mem w
  obtain ⟨hb1, S1, hS1, hbd1, n1, hn1⟩ := h1
  obtain ⟨hb2, S2, hS2, hbd2, n2, hn2⟩ := h2
  unfold RelW
  rw [engineL_evalWord_append, hgx]
  refine ⟨by rw [hb2, hb1]; rfl, (S1.act (evalWord piGen w)) ++ S2,
    inHcirc_append (engineL_inHcirc_act hH hS1) hS2, ?_, n1 + n2, ?_⟩
  · have e1 := engineA_sameBd_append (engineL_sameBd_act (evalWord piGen w) hbd1) hbd2
    refine engineA_sameBd_trans e1 ?_
    rw [hb1] at hbd2 ⊢
    intro a c
    have h := engineL_poly_step D.o g (evalWord piGen w) (D.pt (D.idx z)) (toE6.symm (D.base z))
      (D.pt (D.idx z1)) (D.pt (D.idx z2)) (engineL_Loop D.o 1 w) a c
    have h2 := engineL_Loop_append_one D.o 1 w x
    rw [hgx] at h2
    simp only [ho, one_mul] at h h2 ⊢
    rw [h2]
    simp only [engineA_edgeCoeff_append] at h ⊢
    linear_combination h
  · rw [engineA_plInt_append, engineL_plInt_act hinv hH]
    push_cast
    have : D.fib z2 - D.fib z + (plInt D.F S1 + plInt D.F S2) / D.gs =
        (D.fib z1 - D.fib z + plInt D.F S1 / D.gs) + (D.fib z2 - D.fib z1 + plInt D.F S2 / D.gs) := by ring
    rw [this, hn1, hn2]; ring

end EngineAData

end EinsteinSmallDiameter.Construction.PrequantumCert
