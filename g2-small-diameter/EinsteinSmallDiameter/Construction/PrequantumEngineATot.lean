import EinsteinSmallDiameter.Construction.PrequantumEngineAGP

/-!
# Lemma A, the space `Q ⊂ E7` and the identification relation

`EngineAData` bundles the hypotheses of `prequantisation_exists` with a cover from `engineA_exists_cover`. The
pieces `W i ⊂ E7` are disjoint translated copies of `B(b_i, r_i) × ℝ` (through a fixed linear isomorphism
`engineA_e67 : E6 × ℝ ≃ E7`), `Q = ⋃ W i`, and `Rel` identifies points over the same point of `H°` whose phases
differ by `−(1/g_s) ∫_Σ F'` for a PL filling `Σ ⊂ H°` of the polygon `o → b_i → y → b_j → o`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The hypotheses of `prequantisation_exists` together with a cover as in `engineA_exists_cover`. -/
structure EngineAData where
  gs : ℝ
  F : Form2
  hgs : 0 < gs
  hclosed : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F = 0
  hint : ∀ S : Chain2, S.IsClosed → S.InHcirc → ∃ n : ℤ, plInt F S = 2 * Real.pi * gs * n
  o : H
  b : ℕ → E6
  r : ℕ → ℝ
  ho : o ∈ Hcirc
  hr : ∀ i, 0 < r i ∧ r i ≤ 1
  hball : ∀ i, Metric.ball (b i) (r i) ⊆ engineA_U6
  hseg : ∀ i, SegInHcirc o (toE6.symm (b i))
  hcover : ∀ y ∈ engineA_U6, ∃ i, y ∈ Metric.ball (b i) (r i)

theorem engineA_finrank : Module.finrank ℝ (E6 × ℝ) = Module.finrank ℝ E7 := by
  show Module.finrank ℝ (EuclideanSpace ℝ (Fin 6) × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 7))
  rw [Module.finrank_prod]
  simp

/-- A fixed linear isomorphism `E6 × ℝ ≃ E7` (`ℝ⁶ × ℝ`: point of `H°`, phase). -/
noncomputable def engineA_e67 : (E6 × ℝ) ≃L[ℝ] E7 := ContinuousLinearEquiv.ofFinrankEq engineA_finrank

/-- A unit vector of `E6`, the direction in which the pieces are separated. -/
noncomputable def engineA_u0 : E6 := EuclideanSpace.single 0 1

theorem engineA_norm_u0 : ‖engineA_u0‖ = 1 := by simp [engineA_u0]

/-- The first component (point of `E6`) of `E7 ≃ E6 × ℝ`. -/
noncomputable def engineA_fstL : E7 →L[ℝ] E6 :=
  (ContinuousLinearMap.fst ℝ E6 ℝ).comp (engineA_e67.symm : E7 →L[ℝ] (E6 × ℝ))

/-- The second component (phase) of `E7 ≃ E6 × ℝ`. -/
noncomputable def engineA_sndL : E7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E6 ℝ).comp (engineA_e67.symm : E7 →L[ℝ] (E6 × ℝ))

/-- The vertical unit vector `e(0, 1)` (generator of the circle action). -/
noncomputable def engineA_ev : E7 := engineA_e67 (0, 1)

namespace EngineAData

variable (D : EngineAData)

/-- Translation of piece `i`: `B(b_i, r_i) + τ_i = B(10 i u₀, r_i)`. -/
noncomputable def τ (i : ℕ) : E6 := (10 * (i : ℝ)) • engineA_u0 - D.b i

/-- Piece `i` of `Q`: points `z` with `fstL z − τ_i ∈ B(b_i, r_i)` (any phase). -/
def W (i : ℕ) : Set E7 := {z | engineA_fstL z - D.τ i ∈ Metric.ball (D.b i) (D.r i)}

theorem isOpen_W (i : ℕ) : IsOpen (D.W i) :=
  Metric.isOpen_ball.preimage (engineA_fstL.continuous.sub continuous_const)

theorem W_disj {i j : ℕ} {z : E7} (hi : z ∈ D.W i) (hj : z ∈ D.W j) : i = j := by
  simp only [W, τ, Set.mem_setOf_eq, Metric.mem_ball, dist_eq_norm] at hi hj
  set w := engineA_fstL z
  have h1 : ‖w - (10 * (i : ℝ)) • engineA_u0‖ < 1 := by
    have e : w - ((10 * (i : ℝ)) • engineA_u0 - D.b i) - D.b i = w - (10 * (i : ℝ)) • engineA_u0 := by abel
    rw [e] at hi; exact hi.trans_le (D.hr i).2
  have h2 : ‖w - (10 * (j : ℝ)) • engineA_u0‖ < 1 := by
    have e : w - ((10 * (j : ℝ)) • engineA_u0 - D.b j) - D.b j = w - (10 * (j : ℝ)) • engineA_u0 := by abel
    rw [e] at hj; exact hj.trans_le (D.hr j).2
  have h3 : ‖((10 * (i : ℝ)) - 10 * (j : ℝ)) • engineA_u0‖ < 2 := by
    have e : ((10 * (i : ℝ)) - 10 * (j : ℝ)) • engineA_u0 =
        (w - (10 * (j : ℝ)) • engineA_u0) - (w - (10 * (i : ℝ)) • engineA_u0) := by
      rw [sub_smul]; abel
    rw [e]
    calc _ ≤ ‖w - (10 * (j : ℝ)) • engineA_u0‖ + ‖w - (10 * (i : ℝ)) • engineA_u0‖ := norm_sub_le _ _
      _ < 2 := by linarith
  rw [norm_smul, engineA_norm_u0, mul_one, Real.norm_eq_abs, abs_lt] at h3
  rcases lt_trichotomy i j with h | h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [h3.1]
  · exact h
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [h3.2]

open Classical in
/-- The piece containing `z` (`0` off `Q`). -/
noncomputable def idx (z : E7) : ℕ := if h : ∃ i, z ∈ D.W i then h.choose else 0

theorem idx_eq {i : ℕ} {z : E7} (hz : z ∈ D.W i) : D.idx z = i := by
  have h : ∃ i, z ∈ D.W i := ⟨i, hz⟩
  rw [idx, dif_pos h]
  exact D.W_disj h.choose_spec hz

/-- The open set `Q = ⋃ W i ⊆ E7`. -/
def Qset : Set E7 := ⋃ i, D.W i

theorem isOpen_Qset : IsOpen D.Qset := isOpen_iUnion D.isOpen_W

/-- `Q` as an open subset (an open submanifold of `E7`). -/
def Q : TopologicalSpace.Opens E7 := ⟨D.Qset, D.isOpen_Qset⟩

theorem mem_W_idx {z : E7} (hz : z ∈ D.Qset) : z ∈ D.W (D.idx z) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  rwa [D.idx_eq hi]

/-- The point of `H°` (in `E6`) under `z`. -/
noncomputable def base (z : E7) : E6 := engineA_fstL z - D.τ (D.idx z)

/-- The phase of `z`. -/
@[nolint unusedArguments]
noncomputable def fib (_D : EngineAData) (z : E7) : ℝ := engineA_sndL z

theorem base_mem {z : E7} (hz : z ∈ D.Qset) :
    D.base z ∈ Metric.ball (D.b (D.idx z)) (D.r (D.idx z)) := D.mem_W_idx hz

theorem base_mem_U6 {z : E7} (hz : z ∈ D.Qset) : D.base z ∈ engineA_U6 :=
  D.hball _ (D.base_mem hz)

/-- The centre of piece `i` as a point of `H`. -/
noncomputable def pt (i : ℕ) : H := toE6.symm (D.b i)

/-- **The identification relation**: same point of `H°`, and phases differing by
`−(1/g_s) ∫_Σ F' mod 2π` for a PL filling `Σ ⊂ H°` of the polygon `o → b_i → y → b_j → o`. -/
def Rel (z z' : E7) : Prop :=
  D.base z = D.base z' ∧ ∃ S : Chain2, S.InHcirc ∧
    S.SameBd (engineA_C D.o (D.pt (D.idx z)) (toE6.symm (D.base z)) (D.pt (D.idx z'))) ∧
    ∃ n : ℤ, D.fib z' - D.fib z + plInt D.F S / D.gs = 2 * Real.pi * n

theorem plInt_nil (G : Form2) : plInt G [] = 0 := by simp [plInt]

theorem inHcirc_neg {S : Chain2} (h : S.InHcirc) : S.neg.InHcirc := by
  intro T hT
  obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
  exact h T' hT'

theorem inHcirc_append {S S' : Chain2} (h : S.InHcirc) (h' : S'.InHcirc) : (S ++ S').InHcirc := by
  intro T hT
  rcases List.mem_append.mp hT with hT | hT
  · exact h T hT
  · exact h' T hT

theorem rel_refl (z : E7) : D.Rel z z := by
  refine ⟨rfl, [], fun T hT => by simp at hT, ?_, 0, by simp [plInt_nil]⟩
  intro x y
  rw [engineA_edgeCoeff_nil, engineA_C_self_closed]

theorem rel_symm {z z' : E7} (h : D.Rel z z') : D.Rel z' z := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  refine ⟨hb.symm, S.neg, inHcirc_neg hS, ?_, -n, ?_⟩
  · rw [← hb]
    exact engineA_sameBd_trans (engineA_sameBd_neg hbd) (engineA_sameBd_symm (engineA_C_symm _ _ _ _))
  · rw [engineA_plInt_neg]; push_cast
    have : D.fib z - D.fib z' + -plInt D.F S / D.gs = -(D.fib z' - D.fib z + plInt D.F S / D.gs) := by ring
    rw [this, hn]; ring

theorem rel_trans {z z' z'' : E7} (h : D.Rel z z') (h' : D.Rel z' z'') : D.Rel z z'' := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  obtain ⟨hb', S', hS', hbd', n', hn'⟩ := h'
  refine ⟨hb.trans hb', S ++ S', inHcirc_append hS hS', ?_, n + n', ?_⟩
  · rw [← hb] at hbd'
    exact engineA_sameBd_trans (engineA_sameBd_append hbd hbd') (engineA_C_trans _ _ _ _ _)
  · rw [engineA_plInt_append]; push_cast
    have : D.fib z'' - D.fib z + (plInt D.F S + plInt D.F S') / D.gs =
        (D.fib z' - D.fib z + plInt D.F S / D.gs) + (D.fib z'' - D.fib z' + plInt D.F S' / D.gs) := by ring
    rw [this, hn, hn']; ring

/-- The relation as a setoid on `Q`. -/
def setoid : Setoid D.Q where
  r z z' := D.Rel z z'
  iseqv := ⟨fun z => D.rel_refl z, fun h => D.rel_symm h, fun h h' => D.rel_trans h h'⟩

/-- **Same piece ⇒ phases agree mod `2π`** (the only use of `hint` besides through it: local injectivity,
Hausdorffness, freeness of the circle action). -/
theorem rel_same_piece {z z' : E7} (h : D.Rel z z') (hi : D.idx z = D.idx z') :
    ∃ n : ℤ, D.fib z' - D.fib z = 2 * Real.pi * n := by
  obtain ⟨-, S, hS, hbd, n, hn⟩ := h
  rw [← hi] at hbd
  obtain ⟨m, hm⟩ := D.hint S (engineA_isClosed_of_sameBd hbd (engineA_C_self_closed _ _ _)) hS
  refine ⟨n - m, ?_⟩
  have hg : D.gs ≠ 0 := D.hgs.ne'
  rw [hm] at hn
  have : 2 * Real.pi * D.gs * (m : ℝ) / D.gs = 2 * Real.pi * m := by field_simp
  rw [this] at hn
  push_cast
  linarith

/-- **Existence of fillings**: over a point of `B_i ∩ B_j` the polygon `o → b_i → y → b_j → o` bounds a
PL chain in `H°` (cone from a generic apex, `engineA_exists_apex`). -/
theorem exists_filling {i j : ℕ} {w : E6} (hi : w ∈ Metric.ball (D.b i) (D.r i))
    (hj : w ∈ Metric.ball (D.b j) (D.r j)) :
    ∃ S : Chain2, S.InHcirc ∧ S.SameBd (engineA_C D.o (D.pt i) (toE6.symm w) (D.pt j)) := by
  have hci : toE6 (D.pt i) ∈ Metric.ball (D.b i) (D.r i) := by
    simp [pt, (D.hr i).1]
  have hcj : toE6 (D.pt j) ∈ Metric.ball (D.b j) (D.r j) := by
    simp [pt, (D.hr j).1]
  have hwi : toE6 (toE6.symm w) ∈ Metric.ball (D.b i) (D.r i) := by simpa using hi
  have hwj : toE6 (toE6.symm w) ∈ Metric.ball (D.b j) (D.r j) := by simpa using hj
  obtain ⟨c, -, hc⟩ := engineA_exists_apex
    [(D.o, D.pt i), (D.pt i, toE6.symm w), (toE6.symm w, D.pt j), (D.o, D.pt j)]
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact D.hseg i
      · exact engineA_seg_of_ball (D.hball i) hci hwi
      · exact engineA_seg_of_ball (D.hball j) hwj hcj
      · exact D.hseg j)
    isOpen_univ Set.univ_nonempty
  refine ⟨[(1, c, D.o, D.pt i), (1, c, D.pt i, toE6.symm w), (1, c, toE6.symm w, D.pt j),
    (-1, c, D.o, D.pt j)], ?_, engineA_C_fill _ _ _ _ _⟩
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact hc _ (by simp)
  · exact hc _ (by simp)
  · exact hc _ (by simp)
  · exact hc (D.o, D.pt j) (by simp)

end EngineAData

end EinsteinSmallDiameter.Construction.PrequantumCert
