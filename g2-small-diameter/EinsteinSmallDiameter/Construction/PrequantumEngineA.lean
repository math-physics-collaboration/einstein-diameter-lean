import EinsteinSmallDiameter.Construction.PrequantumAnalytic

/-!
# Lemma A of the engine, staged

This file contains the formal PL chain
algebra used by the construction of `prequantisation_exists'` (file `PrequantumEngineAForm.lean`): boundaries
of tetrahedra and of reversed triangles are zero, the boundary chains `C_ij(y)` of the identifications, and the
integrality of holonomy classes (`engineA_plInt_diff_mem`). It imports `PrequantumAnalytic`, not
`PrequantumEngine`, so that `PrequantumEngine` can import the finished construction.
-/

open scoped ContDiff Manifold Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The negative of a 2-chain. -/
def Chain2.neg (S : Chain2) : Chain2 := S.map fun T => (-T.1, T.2)

theorem engineA_edgeCoeff_append (S S' : Chain2) (x y : H) :
    (S ++ S').edgeCoeff x y = S.edgeCoeff x y + S'.edgeCoeff x y := by
  simp [Chain2.edgeCoeff, List.map_append, List.sum_append]

theorem engineA_edgeCoeff_neg (S : Chain2) (x y : H) :
    S.neg.edgeCoeff x y = - S.edgeCoeff x y := by
  unfold Chain2.edgeCoeff Chain2.neg
  induction S with
  | nil => simp
  | cons T S ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem engineA_plInt_append (G : Form2) (S S' : Chain2) :
    plInt G (S ++ S') = plInt G S + plInt G S' := by
  simp [plInt, List.map_append, List.sum_append]

theorem engineA_plInt_neg (G : Form2) (S : Chain2) : plInt G S.neg = - plInt G S := by
  unfold plInt Chain2.neg
  induction S with
  | nil => simp
  | cons T S ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; push_cast; ring

/-- **Well-definedness of holonomy classes** (stage 1 of Lemma A): two PL 2-chains in `H°` with the same boundary
have `F'`-integrals differing by an element of `2π g_s ℤ`. -/
theorem engineA_plInt_diff_mem {gs : ℝ} {F' : Form2}
    (hint : ∀ S : Chain2, S.IsClosed → S.InHcirc → ∃ n : ℤ, plInt F' S = 2 * Real.pi * gs * n)
    {S S' : Chain2} (hS : S.InHcirc) (hS' : S'.InHcirc) (hb : ∀ x y, S.edgeCoeff x y = S'.edgeCoeff x y) :
    ∃ n : ℤ, plInt F' S - plInt F' S' = 2 * Real.pi * gs * n := by
  have hc : (S ++ S'.neg).IsClosed := fun x y => by
    rw [engineA_edgeCoeff_append, engineA_edgeCoeff_neg, hb]; ring
  have hH : (S ++ S'.neg).InHcirc := by
    intro T hT
    rcases List.mem_append.mp hT with h | h
    · exact hS T h
    · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp h
      exact hS' T' hT'
  obtain ⟨n, hn⟩ := hint _ hc hH
  rw [engineA_plInt_append, engineA_plInt_neg] at hn
  exact ⟨n, by linarith⟩

/-! ### Edge algebra -/

open Classical in
/-- The signed indicator of the oriented edge `a → b` at the edge `x → y` (the summand of `Chain2.edgeCoeff`). -/
noncomputable def engineA_e (a b x y : H) : ℤ :=
  (if a = x ∧ b = y then 1 else 0) - (if a = y ∧ b = x then 1 else 0)

/-- Boundary coefficient of a chain with a first triangle: `∂[p,q,r] = [q,r] − [p,r] + [p,q]`. -/
theorem engineA_edgeCoeff_cons (s : ℤ) (p q r : H) (S : Chain2) (x y : H) :
    Chain2.edgeCoeff ((s, p, q, r) :: S) x y =
      s * (engineA_e q r x y - engineA_e p r x y + engineA_e p q x y) + S.edgeCoeff x y := by
  simp only [Chain2.edgeCoeff, List.map_cons, List.sum_cons, engineA_e]

/-- The empty chain has no boundary. -/
theorem engineA_edgeCoeff_nil (x y : H) : Chain2.edgeCoeff [] x y = 0 := by
  simp [Chain2.edgeCoeff]

/-- Reversing an edge changes the sign of its indicator. -/
theorem engineA_e_swap (a b x y : H) : engineA_e b a x y = - engineA_e a b x y := by
  unfold engineA_e
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- Two chains have the same boundary. -/
def Chain2.SameBd (S S' : Chain2) : Prop := ∀ x y, S.edgeCoeff x y = S'.edgeCoeff x y

theorem engineA_sameBd_refl (S : Chain2) : S.SameBd S := fun _ _ => rfl

theorem engineA_sameBd_symm {S S' : Chain2} (h : S.SameBd S') : S'.SameBd S := fun x y => (h x y).symm

theorem engineA_sameBd_trans {S S' S'' : Chain2} (h : S.SameBd S') (h' : S'.SameBd S'') : S.SameBd S'' :=
  fun x y => (h x y).trans (h' x y)

theorem engineA_sameBd_append {S S' T T' : Chain2} (h : S.SameBd T) (h' : S'.SameBd T') :
    (S ++ S').SameBd (T ++ T') := fun x y => by
  rw [engineA_edgeCoeff_append, engineA_edgeCoeff_append, h, h']

theorem engineA_sameBd_neg {S T : Chain2} (h : S.SameBd T) : S.neg.SameBd T.neg := fun x y => by
  rw [engineA_edgeCoeff_neg, engineA_edgeCoeff_neg, h]

/-- A chain with the boundary of a closed chain is closed. -/
theorem engineA_isClosed_of_sameBd {S T : Chain2} (h : S.SameBd T) (hT : T.IsClosed) : S.IsClosed :=
  fun x y => (h x y).trans (hT x y)

/-- **(E1) `∂∂ = 0`.** The boundary of the tetrahedron `[a,b,c,d]` is closed. -/
theorem engineA_tetra_closed (a b c d : H) :
    Chain2.IsClosed [(1, b, c, d), (-1, a, c, d), (1, a, b, d), (-1, a, b, c)] := by
  intro x y
  simp only [engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  ring

/-- **(E2)** A triangle and its reverse have opposite boundaries. -/
theorem engineA_swap_closed (p q r : H) : Chain2.IsClosed [(1, p, q, r), (1, p, r, q)] := by
  intro x y
  simp only [engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  rw [engineA_e_swap r q]
  ring

/-- The boundary chain of the identifications: `C_ij(w) = T(o, p, w) + T(o, w, q)`, whose boundary is the polygon
`o → p → w → q → o` (`p = b_i`, `q = b_j`). -/
def engineA_C (o p w q : H) : Chain2 := [(1, o, p, w), (1, o, w, q)]

/-- `C_ii(w)` is closed. -/
theorem engineA_C_self_closed (o p w : H) : (engineA_C o p w p).IsClosed := by
  intro x y
  simp only [engineA_C, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination engineA_e_swap p w x y

/-- `C_ji(w) ≡ −C_ij(w)`. -/
theorem engineA_C_symm (o p w q : H) : (engineA_C o q w p).SameBd (engineA_C o p w q).neg := by
  intro x y
  simp only [engineA_C, Chain2.neg, List.map_cons, List.map_nil, engineA_edgeCoeff_cons,
    engineA_edgeCoeff_nil]
  linear_combination engineA_e_swap w q x y + engineA_e_swap p w x y

/-- `C_ij(w) + C_jk(w) ≡ C_ik(w)`. -/
theorem engineA_C_trans (o p w q r : H) :
    (engineA_C o p w q ++ engineA_C o q w r).SameBd (engineA_C o p w r) := by
  intro x y
  simp only [engineA_C, List.cons_append, List.nil_append, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination engineA_e_swap w q x y

/-- Moving the point: `C_ij(w) ≡ C_ij(w₀) + T(p, w, w₀) + T(q, w₀, w)`. -/
theorem engineA_C_move (o p w₀ w q : H) :
    (engineA_C o p w q).SameBd (engineA_C o p w₀ q ++ [(1, p, w, w₀), (1, q, w₀, w)]) := by
  intro x y
  simp only [engineA_C, List.cons_append, List.nil_append, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination engineA_e_swap w q x y - engineA_e_swap w₀ q x y - engineA_e_swap w w₀ x y

/-- Filling by a cone: `T(c,o,p) + T(c,p,w) + T(c,w,q) − T(c,o,q) ≡ C_ij(w)` for any apex `c`. -/
theorem engineA_C_fill (o p w q c : H) :
    Chain2.SameBd [(1, c, o, p), (1, c, p, w), (1, c, w, q), (-1, c, o, q)] (engineA_C o p w q) := by
  intro x y
  simp only [engineA_C, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  ring

/-- The segment `[a, b]` lies in `H°`. -/
def SegInHcirc (a b : H) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → affComb a b b t 0 ∈ Hcirc

end EinsteinSmallDiameter.Construction.PrequantumCert
