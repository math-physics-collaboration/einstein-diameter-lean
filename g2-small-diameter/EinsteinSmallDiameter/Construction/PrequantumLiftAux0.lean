import EinsteinSmallDiameter.Construction.PrequantumEngineAForm

/-!
# Helpers for `PrequantumLift.lean` (chain push-forward and polygon identities)

The cone `engineL_Cg`, push-forward `Chain2.act` of
2-chains by a permutation of `H`, and the edge-by-edge polygon identities used by `relG_congr`, `relG_inv`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The cone from `o` over the polygon `o → g o → g p → g w → q → o` (its boundary is that polygon). -/
def engineL_Cg (o : H) (g : Equiv.Perm H) (p w q : H) : Chain2 :=
  [(1, o, g o, g p), (1, o, g p, g w), (1, o, g w, q)]

theorem engineL_aux_affComb_swap (p q : H) (t : ℝ) : affComb p q q t 0 = affComb q p p (1 - t) 0 := by
  ext <;> simp [affComb] <;> ring

theorem engineL_seg_act {h : Equiv.Perm H} (hh : h ∈ Pi) {a b : H} (hab : SegInHcirc a b) :
    SegInHcirc (h a) (h b) := by
  intro t h0 h1
  have h2 := Pihat_mapsTo_Hcirc (Pi_le_Pihat hh) (hab t h0 h1)
  rw [Pi_isAff hh a b b t 0] at h2
  exact h2

theorem engineL_Cg_fill (o : H) (g : Equiv.Perm H) (p w q c : H) :
    Chain2.SameBd [(1, c, o, g o), (1, c, g o, g p), (1, c, g p, g w), (1, c, g w, q), (-1, c, o, q)]
      (engineL_Cg o g p w q) := by
  intro x y
  simp only [engineL_Cg, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  ring

/-- Push-forward of a 2-chain by a permutation of `H`. -/
def Chain2.act (g : Equiv.Perm H) (S : Chain2) : Chain2 := S.map fun T => (T.1, g T.2.1, g T.2.2.1, g T.2.2.2)

open Classical in
theorem engineL_e_act (g : Equiv.Perm H) (a b x y : H) : engineA_e (g a) (g b) (g x) (g y) = engineA_e a b x y := by
  have h1 : ∀ u v : H, (g u = g v) = (u = v) := fun u v => propext g.injective.eq_iff
  unfold engineA_e
  congr 1 <;> exact if_congr (by rw [h1, h1]) rfl rfl

theorem engineL_edgeCoeff_act (g : Equiv.Perm H) (S : Chain2) (x y : H) :
    (S.act g).edgeCoeff (g x) (g y) = S.edgeCoeff x y := by
  induction S with
  | nil => simp [Chain2.act, engineA_edgeCoeff_nil]
  | cons T S ih =>
    obtain ⟨s, p, q, r⟩ := T
    have := ih
    simp only [Chain2.act, List.map_cons] at this ⊢
    rw [engineA_edgeCoeff_cons, engineA_edgeCoeff_cons, this]
    simp only [engineL_e_act]

theorem engineL_sameBd_act (g : Equiv.Perm H) {S S' : Chain2} (h : S.SameBd S') : (S.act g).SameBd (S'.act g) := by
  intro x y
  have h1 := engineL_edgeCoeff_act g S (g⁻¹ x) (g⁻¹ y)
  have h2 := engineL_edgeCoeff_act g S' (g⁻¹ x) (g⁻¹ y)
  have e1 : g (g⁻¹ x) = x := by simp
  have e2 : g (g⁻¹ y) = y := by simp
  rw [e1, e2] at h1 h2
  rw [h1, h2, h]

theorem engineL_act_append (g : Equiv.Perm H) (S S' : Chain2) : (S ++ S').act g = S.act g ++ S'.act g := by
  simp [Chain2.act]

theorem engineL_act_neg (g : Equiv.Perm H) (S : Chain2) : S.neg.act g = (S.act g).neg := by
  simp [Chain2.act, Chain2.neg, Function.comp_def]

theorem engineL_plInt_act {G : Form2} (hG : FormPiInvariant G) {g : Equiv.Perm H} (hg : g ∈ Pi) (S : Chain2) :
    plInt G (S.act g) = plInt G S := by
  simp only [plInt, Chain2.act, List.map_map, Function.comp_def, triInt_act hG hg]

theorem engineL_triSet_act {g : Equiv.Perm H} (hg : g ∈ Pi) (p q r : H) :
    triSet (g p) (g q) (g r) ⊆ g '' triSet p q r := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  exact ⟨affComb p q r s t, ⟨s, t, hs, ht, hst, rfl⟩, Pi_isAff hg p q r s t⟩

theorem engineL_inHcirc_act {g : Equiv.Perm H} (hg : g ∈ Pi) {S : Chain2} (h : S.InHcirc) : (S.act g).InHcirc := by
  intro T hT
  obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
  intro x hx
  obtain ⟨u, hu, rfl⟩ := engineL_triSet_act hg _ _ _ hx
  exact Pihat_mapsTo_Hcirc (Pi_le_Pihat hg) (h T' hT' hu)

theorem engineL_act_C (g : Equiv.Perm H) (o p w q : H) :
    (engineA_C o p w q).act g = engineA_C (g o) (g p) (g w) (g q) := rfl

/-- polygon identity of `relG_congr`. -/
theorem engineL_poly_congr (o : H) (g : Equiv.Perm H) (p y k bj bl : H) :
    ((engineL_Cg o g p y bj).neg ++ engineA_C (g o) (g p) (g y) (g k) ++ engineL_Cg o g k y bl).SameBd
      (engineA_C o bj (g y) bl) := by
  intro x z
  simp only [engineL_Cg, engineA_C, Chain2.neg, List.map_cons, List.map_nil, engineA_edgeCoeff_append,
    List.cons_append, List.nil_append, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination (-1) * engineA_e_swap (g y) bj x z + engineA_e_swap (g k) (g y) x z

theorem engineL_poly_inv (o : H) (g : Equiv.Perm H) (p y q : H) :
    ((engineL_Cg o g p y q).act g⁻¹).neg.SameBd (engineL_Cg o g⁻¹ q (g y) p) := by
  intro x z
  have e : ∀ u, g⁻¹ (g u) = u := fun u => by simp
  simp only [engineL_Cg, Chain2.act, Chain2.neg, List.map_cons, List.map_nil, e,
    engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination (-1) * engineA_e_swap (g⁻¹ o) o x z - engineA_e_swap y (g⁻¹ q) x z - engineA_e_swap y p x z

namespace EngineAData

variable (D : EngineAData)

/-- **The twisted relation**: `z'` lies over `g · (point of z)` and its phase is that of `z` corrected by a filling of
`o → g o → g b_i → g y → b_j → o`. -/
def RelG (g : Equiv.Perm H) (z z' : E7) : Prop :=
  toE6.symm (D.base z') = g (toE6.symm (D.base z)) ∧ ∃ S : Chain2, S.InHcirc ∧
    S.SameBd (engineL_Cg D.o g (D.pt (D.idx z)) (toE6.symm (D.base z)) (D.pt (D.idx z'))) ∧
    ∃ n : ℤ, D.fib z' - D.fib z + plInt D.F S / D.gs = 2 * Real.pi * n

theorem relG_add_ev {g : Equiv.Perm H} {z z' : E7} (t : ℝ) (h : D.RelG g z z') :
    D.RelG g (z + t • engineA_ev) (z' + t • engineA_ev) := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  refine ⟨by rw [base_add_ev, base_add_ev, hb], S, hS, ?_, n, ?_⟩
  · rw [idx_add_ev, idx_add_ev, base_add_ev]; exact hbd
  · rw [fib_add_ev, fib_add_ev]; linarith

end EngineAData

end EinsteinSmallDiameter.Construction.PrequantumCert
