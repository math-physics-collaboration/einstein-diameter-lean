import EinsteinSmallDiameter.Construction.PrequantumLift
import EinsteinSmallDiameter.Construction.PrequantumDoublingC

/-!
# The doubled bundle as a quotient over the same pieces

Let `D` be the data of `PrequantumEngineATot` for `F₂ = F/2 − δ` (base point `ptO`). Since `σ^*F₂ = −F₂`
(`F` and `δ` are `σ`-odd), the doubled curvature is `F − 2δ = F₂ − σ^*F₂ = 2F₂`, and the doubled bundle `L` is the
bundle of `PrequantumEngineAForm` for the data `D.dblD` (same pieces, same base point, form `2F₂`).
In the path model a point of `D` is (path `γ : o → y`, phase `s`), and
`dbl([γ, s], [γ', s']) = [γ, s − s' + (1/g_s) ∫_{Σ'} F₂]` with `∂Σ' = γ' − β − σγ`, `β : o → b_m → σ o` a fixed path
(`RelD`). This file states the facts needed as lemmas and proves `exists_doubled_core'`, the exact statement of
`exists_doubled_core`, from them.
-/

open scoped ContDiff Manifold Topology Matrix

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The cone from `o` over the polygon `o → p' → σ w → σ p → σ o → m → o` (boundary `γ' − σγ − β`). -/
def engineD_C (o p' w p m : H) : Chain2 :=
  [(1, o, p', sigma w), (1, o, sigma w, sigma p), (1, o, sigma p, sigma o), (1, o, sigma o, m)]

theorem engineD_form (F δ : Form2) : F - (2 : ℝ) • δ = (2 : ℝ) • ((1 / 2 : ℝ) • F - δ) := by
  module

/-- **Lemma (equivariance of `F₂`).** `F/2 − δ` is `Π̂`-equivariant when `F` and `δ` are (as `formEquivariant_lin`
in `PrequantumMain`, which cannot be imported here). -/
theorem engineD_equiv {F δ : Form2} (hF : FormEquivariant F) (hδ : FormEquivariant δ) :
    FormEquivariant ((1 / 2 : ℝ) • F - δ) := by
  intro g y v
  have e1 := hF g y v
  have e2 := hδ g y v
  have key : ∀ (y : HcircOpens) (v : Fin 2 → TangentSpace 𝓘(ℝ, E6) y),
      ((1 / 2 : ℝ) • F - δ).val y v = (1 / 2 : ℝ) * F.val y v - δ.val y v := fun y v => rfl
  refine (key _ _).trans ?_
  rw [e1, e2]
  have k2 : ((1 / 2 : ℝ) • F - δ).val y v = (1 / 2 : ℝ) * F.val y v - δ.val y v := key y v
  rw [k2]
  ring

/-- `σ` is affine, so it commutes with `affComb`. -/
theorem dq_affComb_sigma (p q r : H) (s t : ℝ) :
    sigma (affComb p q r s t) = affComb (sigma p) (sigma q) (sigma r) s t := by
  obtain ⟨A, b, hz, -⟩ := actPihat_mfderiv sigmaHat
  exact affComb_map (π := sigma) hz p q r s t

/-- `σ` preserves `H°`. -/
theorem dq_sigma_mem {y : H} (h : y ∈ Hcirc) : sigma y ∈ Hcirc :=
  Pihat_mapsTo_Hcirc sigmaHat.2 h

/-- `σ` maps segments of `H°` to segments of `H°`. -/
theorem dq_seg_sigma {a b : H} (h : SegInHcirc a b) : SegInHcirc (sigma a) (sigma b) := by
  intro t h0 h1
  have := dq_sigma_mem (h t h0 h1)
  rwa [dq_affComb_sigma] at this

/-- Segments of `H°` reversed. -/
theorem dq_seg_symm {a b : H} (h : SegInHcirc a b) : SegInHcirc b a := by
  intro t h0 h1
  have := h (1 - t) (by linarith) (by linarith)
  have e : affComb b a a t 0 = affComb a b b (1 - t) 0 := by
    apply H.ext <;> simp [affComb] <;> ring
  rwa [e]

/-- The cone from `c` over the closed hexagon `a b d e f g`. -/
def dq_cone (c a b d e f g : H) : Chain2 :=
  [(1, c, a, b), (1, c, b, d), (1, c, d, e), (1, c, e, f), (1, c, f, g), (1, c, g, a)]

/-- The cone over the hexagon has the boundary of `engineD_C`. -/
theorem dq_cone_sameBd (c o p' w p m : H) :
    (dq_cone c o p' (sigma w) (sigma p) (sigma o) m).SameBd (engineD_C o p' w p m) := by
  intro x y
  simp only [dq_cone, engineD_C, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination engineA_e_swap o m x y

/-- The orientation character of `σ̂` is `−1`. -/
theorem dq_wsigma : ((wPihat sigmaHat : ℤˣ) : ℤ) = -1 := by
  have h : (sigmaHat : Pihat).1 ∉ Pi := sigma_not_mem_Pi
  have : wPihat sigmaHat = -1 := by
    simp [wPihat, h]
  rw [this]; rfl

/-- `σ^*G = −G` pointwise (flat form of `FormEquivariant` at `σ̂`). -/
theorem dq_formAt_sigma {G : Form2} (hG : FormEquivariant G) (y : H) (u v : E6)
    {A : E6 →L[ℝ] E6} {b : E6} (hz : ∀ z : H, toE6 (sigma z) = A (toE6 z) + b)
    (hd : ∀ (y : HcircOpens) (v : E6), mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat sigmaHat) y v = A v) :
    formAt G (sigma y) (A u) (A v) = - formAt G y u v := by
  by_cases hy : y ∈ Hcirc
  · have hhy : sigma y ∈ Hcirc := dq_sigma_mem hy
    unfold formAt
    rw [dif_pos hy, dif_pos hhy]
    have := hG sigmaHat ⟨y, hy⟩ ![u, v]
    simp only [hd] at this
    have e : actPihat sigmaHat ⟨y, hy⟩ = ⟨sigma y, hhy⟩ := Subtype.ext rfl
    rw [e, dq_wsigma] at this
    have h3 : (G.val ⟨sigma y, hhy⟩) ![A u, A v] = (G.val ⟨sigma y, hhy⟩) (fun i => A (![u, v] i)) := by
      congr 1; funext i; fin_cases i <;> rfl
    rw [h3, this]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; rfl
  · have hhy : sigma y ∉ Hcirc := fun H' => hy (by
      have := dq_sigma_mem H'; rwa [DblCore.sigma_sigma_apply] at this)
    unfold formAt
    rw [dif_neg hy, dif_neg hhy]; simp


/-- `∫_{σ[p,q,r]} G = −∫_{[p,q,r]} G` for `σ`-odd `G`. -/
theorem dq_triInt_sigma {G : Form2} (hG : FormEquivariant G) (p q r : H) :
    triInt G (sigma p) (sigma q) (sigma r) = - triInt G p q r := by
  obtain ⟨A, b, hz, hd⟩ := actPihat_mfderiv sigmaHat
  have hz' : ∀ z : H, toE6 (sigma z) = A (toE6 z) + b := hz
  unfold triInt
  rw [← MeasureTheory.integral_neg]
  congr 1
  funext st
  rw [← affComb_map hz', toE6_sub_map hz', toE6_sub_map hz']
  exact dq_formAt_sigma hG _ _ _ hz' hd

/-- The chain `σ_* S`. -/
def dq_sigC (S : Chain2) : Chain2 := S.map fun T => (T.1, sigma T.2.1, sigma T.2.2.1, sigma T.2.2.2)

/-- `∫_{σ_*S} G = −∫_S G`. -/
theorem dq_plInt_sigC {G : Form2} (hG : FormEquivariant G) (S : Chain2) :
    plInt G (dq_sigC S) = - plInt G S := by
  unfold plInt dq_sigC
  induction S with
  | nil => simp
  | cons T S ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, dq_triInt_sigma hG]; ring

/-- `σ` is an involution. -/
theorem dq_sigma_eq_iff (a x : H) : sigma a = x ↔ a = sigma x :=
  ⟨fun h => by rw [← h, DblCore.sigma_sigma_apply], fun h => by rw [h, DblCore.sigma_sigma_apply]⟩

open Classical in
/-- `σ`-equivariance of the edge indicator. -/
theorem dq_e_sigma (a b x y : H) : engineA_e (sigma a) (sigma b) x y = engineA_e a b (sigma x) (sigma y) := by
  have h1 : (sigma a = x ∧ sigma b = y) ↔ (a = sigma x ∧ b = sigma y) := by
    rw [dq_sigma_eq_iff, dq_sigma_eq_iff]
  have h2 : (sigma a = y ∧ sigma b = x) ↔ (a = sigma y ∧ b = sigma x) := by
    rw [dq_sigma_eq_iff, dq_sigma_eq_iff]
  unfold engineA_e
  simp only [h1, h2]

/-- `σ`-invariance of the edge indicator. -/
@[simp] theorem dq_e_sigma' (a b x y : H) :
    engineA_e (sigma a) (sigma b) (sigma x) (sigma y) = engineA_e a b x y := by
  rw [dq_e_sigma, DblCore.sigma_sigma_apply, DblCore.sigma_sigma_apply]

/-- Boundary coefficients of `σ_*S`. -/
theorem dq_ec_sigC (S : Chain2) (x y : H) :
    (dq_sigC S).edgeCoeff x y = S.edgeCoeff (sigma x) (sigma y) := by
  induction S with
  | nil =>
    show Chain2.edgeCoeff [] x y = _
    rw [engineA_edgeCoeff_nil, engineA_edgeCoeff_nil]
  | cons T S ih =>
    obtain ⟨s, p, q, r⟩ := T
    have h : dq_sigC ((s, p, q, r) :: S) = (s, sigma p, sigma q, sigma r) :: dq_sigC S := rfl
    rw [h, engineA_edgeCoeff_cons, engineA_edgeCoeff_cons, ih, dq_e_sigma, dq_e_sigma, dq_e_sigma]

/-- `σ_*` preserves `InHcirc`. -/
theorem dq_sigC_inH {S : Chain2} (h : S.InHcirc) : (dq_sigC S).InHcirc := by
  intro T hT
  obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
  rintro x ⟨s, t, hs, ht, hst, rfl⟩
  rw [← dq_affComb_sigma]
  exact dq_sigma_mem (h T' hT' ⟨s, t, hs, ht, hst, rfl⟩)


namespace EngineAData

variable (D : EngineAData)

/-- The doubled data: same pieces and base point, curvature `FL = 2 F₂`. -/
def dblD (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) : EngineAData where
  gs := D.gs
  F := FL
  hgs := D.hgs
  hclosed := by rw [hFL, map_smul, D.hclosed, smul_zero]
  hint := fun S hS hSH => by
    obtain ⟨n, hn⟩ := D.hint S hS hSH
    refine ⟨2 * n, ?_⟩
    have h := plInt_linear hSH 2 0 0 D.F 0 0
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [hFL, h, hn]; push_cast; ring
  o := D.o
  b := D.b
  r := D.r
  ho := D.ho
  hr := D.hr
  hball := D.hball
  hseg := D.hseg
  hcover := D.hcover

/-- **The doubling relation** on representatives: `z` over `y` (piece `i`), `z'` over `σ y` (piece `k`), `zL` over `y`
in the doubled data, phase `fib zL = fib z − fib z' + (1/g_s) ∫_{Σ'} F₂ mod 2π` with `Σ'` a filling of
`o → b_k → σ y → σ b_i → σ o → b_m → o`. The clause `idx zL = idx z` is needed: without it `zL` may lie
in another piece `j` over `y`, and `(y, j, u)`, `(y, i, u)` are not identified in the doubled bundle (their gluing phase
`2 plInt F₂ S_{ji}/g_s` is generically not in `2πℤ`), so `relD_congr` is false (take `w = z`, `w' = z'`, `zL` in piece `j`,
`wL` in piece `i`). -/
def RelD (m : ℕ) (z z' zL : E7) : Prop :=
  toE6.symm (D.base z') = sigma (toE6.symm (D.base z)) ∧ D.base zL = D.base z ∧ D.idx zL = D.idx z ∧
    ∃ S : Chain2, S.InHcirc ∧
      S.SameBd (engineD_C D.o (D.pt (D.idx z')) (toE6.symm (D.base z)) (D.pt (D.idx z)) (D.pt m)) ∧
      ∃ n : ℤ, D.fib zL - (D.fib z - D.fib z') - plInt D.F S / D.gs = 2 * Real.pi * n

/-- **Lemma (existence of doubled partners).** Proof plan: `zL = z + t ev` for a suitable phase `t`, after a filling of
the six-gon by `engineA_exists_apex` (segments `[o, b_k]`, `[o, b_m]` from `D.hseg`; `[b_k, σ y]`, `[b_m, σ o]` in
balls; `σ[o, b_i]`, `σ[b_i, y]` images of segments in `H°` under the affine `σ ∈ Π̂` preserving `H°`). -/
theorem relD_exists (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) {z z' : E7}
    (hz : z ∈ D.Qset) (hz' : z' ∈ D.Qset) (hc : toE6.symm (D.base z') = sigma (toE6.symm (D.base z))) :
    ∃ zL ∈ D.Qset, D.RelD m z z' zL := by
  set i := D.idx z with hi
  set k := D.idx z' with hk
  set yH := toE6.symm (D.base z) with hyH
  have hbi : D.base z ∈ Metric.ball (D.b i) (D.r i) := D.base_mem hz
  have hbk : D.base z' ∈ Metric.ball (D.b k) (D.r k) := D.base_mem hz'
  have hci : toE6 (D.pt i) ∈ Metric.ball (D.b i) (D.r i) := by simp [pt, (D.hr i).1]
  have hck : toE6 (D.pt k) ∈ Metric.ball (D.b k) (D.r k) := by simp [pt, (D.hr k).1]
  have hcm : toE6 (D.pt m) ∈ Metric.ball (D.b m) (D.r m) := by simp [pt, (D.hr m).1]
  have hyi : toE6 yH ∈ Metric.ball (D.b i) (D.r i) := by simpa [hyH] using hbi
  have hP2 : toE6 (sigma yH) ∈ Metric.ball (D.b k) (D.r k) := by
    rw [← hc]; simpa using hbk
  obtain ⟨c, -, hcc⟩ := engineA_exists_apex
    [(D.o, D.pt k), (D.pt k, sigma yH), (sigma yH, sigma (D.pt i)), (sigma (D.pt i), sigma D.o),
      (sigma D.o, D.pt m), (D.pt m, D.o)]
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact D.hseg k
      · exact engineA_seg_of_ball (D.hball k) hck hP2
      · exact dq_seg_sigma (engineA_seg_of_ball (D.hball i) hyi hci)
      · exact dq_seg_sigma (dq_seg_symm (D.hseg i))
      · exact engineA_seg_of_ball (D.hball m) hm hcm
      · exact dq_seg_symm (D.hseg m))
    isOpen_univ Set.univ_nonempty
  set S := dq_cone c D.o (D.pt k) (sigma yH) (sigma (D.pt i)) (sigma D.o) (D.pt m) with hS
  have hSH : S.InHcirc := by
    intro T hT
    simp only [hS, dq_cone, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact hcc _ (by simp)
  have hbd : S.SameBd (engineD_C D.o (D.pt k) yH (D.pt i) (D.pt m)) := dq_cone_sameBd _ _ _ _ _ _
  refine ⟨z + (plInt D.F S / D.gs - D.fib z') • engineA_ev, (D.Qset_add_ev z _).2 hz, hc, D.base_add_ev z _, (D.idx_add_ev z _), S, hSH, hbd, 0, ?_⟩
  rw [D.fib_add_ev]; push_cast; ring


/-- **Lemma (doubling respects the identifications).** If `z ∼ w`, `z' ∼ w'` and `zL`, `wL` are doubled partners, then
`zL ∼ wL` for the doubled data. Proof plan: the new filling is
`S_w ++ (σ•S_{zw}) ++ S_{z'w'}.neg ++ S_z.neg`-type, boundaries by chain algebra; integrals:
`triInt F₂ (σp) (σq) (σr) = −triInt F₂ p q r` (`hF2` with `w σ = −1`, as `triInt_act`), so the phases change by
`−(2/g_s)∫ F₂ = −(1/g_s) ∫ (2F₂)` as the doubled relation requires. -/
theorem relD_congr (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ)
    {z z' zL w w' wL : E7} (hzw : D.Rel z w) (hzw' : D.Rel z' w') (h1 : D.RelD m z z' zL)
    (h2 : D.RelD m w w' wL) : (D.dblD FL hFL).Rel zL wL := by
  obtain ⟨hb, Szw, hSzw, hbdzw, n1, hn1⟩ := hzw
  obtain ⟨hb', Sp, hSp, hbdp, n2, hn2⟩ := hzw'
  obtain ⟨c1, bL1, i1, S1, hS1, hbd1, n3, hn3⟩ := h1
  obtain ⟨c2, bL2, i2, S2, hS2, hbd2, n4, hn4⟩ := h2
  have hx : D.base zL = D.base wL := by rw [bL1, bL2, hb]
  -- the closed chain
  set X := dq_sigC (S2 ++ S1.neg ++ Sp) with hX
  set K := Szw ++ X.neg with hK
  have hKH : K.InHcirc :=
    inHcirc_append hSzw (inHcirc_neg (dq_sigC_inH (inHcirc_append (inHcirc_append hS2 (inHcirc_neg hS1)) hSp)))
  have hKc : K.IsClosed := by
    intro x y
    rw [hK, engineA_edgeCoeff_append, engineA_edgeCoeff_neg, hX, dq_ec_sigC]
    simp only [engineA_edgeCoeff_append, engineA_edgeCoeff_neg]
    have e1 := hbdzw x y
    have e2 := hbd2 (sigma x) (sigma y)
    have e3 := hbd1 (sigma x) (sigma y)
    have e4 := hbdp (sigma x) (sigma y)
    rw [c1] at e4
    rw [← hb] at e2
    simp only [engineD_C, engineA_C, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil, dq_e_sigma'] at e1 e2 e3 e4
    have s1 := engineA_e_swap D.o (D.pt (D.idx w)) x y
    have s2 := engineA_e_swap D.o (D.pt (D.idx z)) x y
    have s3 := engineA_e_swap (D.pt (D.idx z)) (toE6.symm (D.base z)) x y
    have s4 := engineA_e_swap (D.pt (D.idx w')) (sigma (toE6.symm (D.base z))) (sigma x) (sigma y)
    linarith
  obtain ⟨N0, hN0⟩ := D.hint K hKc hKH
  have hpK : plInt D.F K = plInt D.F Szw + (plInt D.F S2 - plInt D.F S1 + plInt D.F Sp) := by
    rw [hK, engineA_plInt_append, engineA_plInt_neg, hX, dq_plInt_sigC hF2, engineA_plInt_append,
      engineA_plInt_append, engineA_plInt_neg]
    ring
  have hL : plInt FL Szw = 2 * plInt D.F Szw := by
    have h := plInt_linear hSzw 2 0 0 D.F 0 0
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [hFL, h]
  have hg : D.gs ≠ 0 := D.hgs.ne'
  refine ⟨hx, Szw, hSzw, ?_, n1 - n2 + n4 - n3 + N0, ?_⟩
  · show Chain2.SameBd Szw (engineA_C D.o (D.pt (D.idx zL)) (toE6.symm (D.base zL)) (D.pt (D.idx wL)))
    rw [i1, i2, bL1]; exact hbdzw
  · show D.fib wL - D.fib zL + plInt FL Szw / D.gs = _
    rw [hL]
    rw [hpK] at hN0
    have hN0' : (plInt D.F Szw + (plInt D.F S2 - plInt D.F S1 + plInt D.F Sp)) / D.gs = 2 * Real.pi * N0 := by
      rw [hN0]; field_simp
    push_cast
    simp only [add_div, sub_div] at hN0'
    have e : 2 * plInt D.F Szw / D.gs = 2 * (plInt D.F Szw / D.gs) := by ring
    rw [e]
    linear_combination hn4 - hn3 + hn1 - hn2 + hN0'


/-- **Lemma (injectivity modulo the diagonal circle).** Doubled partners of `(z, z')` and `(w, w')` that are
identified come from pairs identified up to one common rotation. Proof plan: reverse the chain algebra of
`relD_congr`; the common rotation is the phase defect. -/
theorem relD_eq (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ)
    {z z' zL w w' wL : E7} (h1 : D.RelD m z z' zL) (h2 : D.RelD m w w' wL)
    (h : (D.dblD FL hFL).Rel zL wL) :
    ∃ t : ℝ, D.Rel (z + t • engineA_ev) w ∧ D.Rel (z' + t • engineA_ev) w' := by
  obtain ⟨c1, bL1, i1, S1, hS1, hbd1, n3, hn3⟩ := h1
  obtain ⟨c2, bL2, i2, S2, hS2, hbd2, n4, hn4⟩ := h2
  obtain ⟨hx, S, hS, hbd, n, hn⟩ := h
  have hx' : D.base zL = D.base wL := hx
  have hbd' : S.SameBd (engineA_C D.o (D.pt (D.idx z)) (toE6.symm (D.base z)) (D.pt (D.idx w))) := by
    have : S.SameBd (engineA_C D.o (D.pt (D.idx zL)) (toE6.symm (D.base zL)) (D.pt (D.idx wL))) := hbd
    rwa [i1, i2, bL1] at this
  have hbzw : D.base z = D.base w := by rw [← bL1, ← bL2, hx']
  have hL : plInt FL S = 2 * plInt D.F S := by
    have h := plInt_linear hS 2 0 0 D.F 0 0
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [hFL, h]
  have hg : D.gs ≠ 0 := D.hgs.ne'
  have hn' : D.fib wL - D.fib zL + 2 * plInt D.F S / D.gs = 2 * Real.pi * n := by
    have : D.fib wL - D.fib zL + plInt FL S / D.gs = 2 * Real.pi * n := hn
    rw [hL] at this; exact this
  set t := D.fib w - D.fib z + plInt D.F S / D.gs with ht
  refine ⟨t, ⟨by rw [D.base_add_ev, hbzw], S, hS, ?_, 0, ?_⟩, ?_⟩
  · rw [D.idx_add_ev, D.base_add_ev]; exact hbd'
  · rw [D.fib_add_ev, ht]; push_cast; ring
  · have c2' : toE6.symm (D.base w') = sigma (toE6.symm (D.base w)) := c2
    set Sb := dq_sigC S ++ S2.neg ++ S1 with hSb
    have hSbH : Sb.InHcirc :=
      inHcirc_append (inHcirc_append (dq_sigC_inH hS) (inHcirc_neg hS2)) hS1
    have hbw' : D.base z' = D.base w' := by
      apply toE6.symm.injective
      rw [c1, c2', hbzw]
    refine ⟨by rw [D.base_add_ev, hbw'], Sb, hSbH, ?_, n4 - n3 - n, ?_⟩
    · rw [D.idx_add_ev, D.base_add_ev]
      intro x y
      rw [hSb, engineA_edgeCoeff_append, engineA_edgeCoeff_append, engineA_edgeCoeff_neg, dq_ec_sigC]
      have e1 := hbd' (sigma x) (sigma y)
      have e2 := hbd2 x y
      have e3 := hbd1 x y
      rw [← hbzw] at e2
      rw [c1]
      rw [← hbzw] at hbd2
      simp only [engineD_C, engineA_C, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil] at e1 e2 e3 ⊢
      simp only [← dq_e_sigma] at e1
      have s1 := engineA_e_swap (sigma (toE6.symm (D.base z))) (D.pt (D.idx w')) x y
      have s2 := engineA_e_swap (sigma (D.pt (D.idx z))) (sigma (toE6.symm (D.base z))) x y
      have s3 := engineA_e_swap (sigma D.o) (sigma (D.pt (D.idx z))) x y
      have s4 := engineA_e_swap (sigma D.o) (sigma (D.pt (D.idx w))) x y
      linarith
    · have hp : plInt D.F Sb = - plInt D.F S - plInt D.F S2 + plInt D.F S1 := by
        rw [hSb, engineA_plInt_append, engineA_plInt_append, engineA_plInt_neg, dq_plInt_sigC hF2]
        ring
      rw [D.fib_add_ev, hp, ht]
      simp only [add_div, sub_div, neg_div]
      push_cast
      have e : 2 * plInt D.F S / D.gs = 2 * (plInt D.F S / D.gs) := by ring
      rw [e] at hn'
      linear_combination hn4 - hn3 - hn'


theorem relD_rot (m : ℕ) {z z' zL : E7} (t : ℝ) (h : D.RelD m z z' zL) :
    D.RelD m (z + t • engineA_ev) z' (zL + t • engineA_ev) := by
  obtain ⟨hb, hL, hi, S, hS, hbd, n, hn⟩ := h
  refine ⟨by rw [base_add_ev]; exact hb, by rw [base_add_ev, base_add_ev, hL], by simp only [idx_add_ev, hi], S, hS, ?_, n, ?_⟩
  · rw [idx_add_ev, base_add_ev]; exact hbd
  · rw [fib_add_ev, fib_add_ev]; linarith

theorem relD_rot_diag (m : ℕ) {z z' zL : E7} (t : ℝ) (h : D.RelD m z z' zL) :
    D.RelD m (z + t • engineA_ev) (z' + t • engineA_ev) zL := by
  obtain ⟨hb, hL, hi, S, hS, hbd, n, hn⟩ := h
  refine ⟨by rw [base_add_ev, base_add_ev]; exact hb, by rw [base_add_ev, hL], by simp only [idx_add_ev, hi], S, hS, ?_, n, ?_⟩
  · rw [idx_add_ev, idx_add_ev, base_add_ev]; exact hbd
  · rw [fib_add_ev, fib_add_ev]; linarith

/-- **Lemma (surjectivity).** Every point of the doubled data is a doubled partner: take `z = zL` (same point, same
piece), `z'` over `σ y` by `relD_exists`-type filling with the phase solved for. -/
theorem relD_surj (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m)) {zL : E7} (hzL : zL ∈ D.Qset) :
    ∃ z ∈ D.Qset, ∃ z' ∈ D.Qset, D.RelD m z z' zL := by
  have hyH : toE6.symm (D.base zL) ∈ Hcirc := D.base_mem_U6 hzL |> fun h => by simpa [engineA_U6] using h
  have hσ : sigma (toE6.symm (D.base zL)) ∈ Hcirc := dq_sigma_mem hyH
  have hU : toE6 (sigma (toE6.symm (D.base zL))) ∈ engineA_U6 := by simpa [engineA_U6] using hσ
  obtain ⟨k, hk⟩ := D.hcover _ hU
  set z'0 := D.sec k (toE6 (sigma (toE6.symm (D.base zL)))) with hz'0
  have hW : z'0 ∈ D.W k := D.sec_mem hk
  have hQ : z'0 ∈ D.Qset := Set.mem_iUnion.2 ⟨k, hW⟩
  have hc : toE6.symm (D.base z'0) = sigma (toE6.symm (D.base zL)) := by
    rw [hz'0, D.base_sec hk]; simp
  obtain ⟨zL1, hzL1, h⟩ := D.relD_exists m hm hzL hQ hc
  have h' := h
  obtain ⟨hb1, hL1, hi1, S, hS, hbd, n, hn⟩ := h
  set t := D.fib zL1 - D.fib zL with ht
  have hrot : zL1 = zL + t • engineA_ev := by
    have hbb : engineA_fstL zL1 = engineA_fstL zL + 0 := by
      have := hL1; simp only [base, hi1] at this
      rw [add_zero]; exact sub_left_injective this
    have hss : engineA_sndL zL1 = engineA_sndL zL + t := by
      rw [ht]; simp [fib]
    have := e67_eq hbb hss
    rw [this]
    congr 1
    have : ((0 : E6), t) = t • ((0 : E6), (1 : ℝ)) := by simp
    rw [this, map_smul]; rfl
  rw [hrot] at h'
  have h2 := D.relD_rot m (-t) h'
  have h3 := D.relD_rot_diag m t h2
  have hA : (zL + (-t) • engineA_ev) + t • engineA_ev = zL := by
    rw [add_assoc, ← add_smul]; simp
  have hB : zL + t • engineA_ev + (-t) • engineA_ev = zL := by
    rw [add_assoc, ← add_smul]; simp
  rw [hA, hB] at h3
  exact ⟨zL, hzL, z'0 + t • engineA_ev, (D.Qset_add_ev z'0 t).2 hQ, h3⟩


/-- Compatible pairs: `q` lies over `σ (proj p)`. -/
def compat (p q : D.P) : Prop := (D.proj q : H) = sigma (D.proj p : H)

open Classical in
/-- **The doubling map** on the total spaces (junk value on incompatible pairs). -/
noncomputable def dbl (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ) (p q : D.P) : (D.dblD FL hFL).P :=
  if h : ∃ (z z' : D.Q) (zL : (D.dblD FL hFL).Q), D.qmk z = p ∧ D.qmk z' = q ∧ D.RelD m z z' zL
  then (D.dblD FL hFL).qmk h.choose_spec.choose_spec.choose
  else (D.dblD FL hFL).qmk ⟨(Quotient.out p : D.Q).1, (Quotient.out p).2⟩

theorem dbl_qmk (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ)
    {z z' : D.Q} {zL : (D.dblD FL hFL).Q} (h : D.RelD m z z' zL) :
    D.dbl FL hFL m (D.qmk z) (D.qmk z') = (D.dblD FL hFL).qmk zL := by
  have hex : ∃ (z₁ z₁' : D.Q) (zL₁ : (D.dblD FL hFL).Q), D.qmk z₁ = D.qmk z ∧ D.qmk z₁' = D.qmk z' ∧
      D.RelD m z₁ z₁' zL₁ := ⟨z, z', zL, rfl, rfl, h⟩
  rw [dbl, dif_pos hex]
  obtain ⟨e1, e2, e3⟩ := hex.choose_spec.choose_spec.choose_spec
  rw [(D.dblD FL hFL).qmk_eq_iff]
  exact D.relD_congr hF2 FL hFL m ((D.qmk_eq_iff _ _).1 e1) ((D.qmk_eq_iff _ _).1 e2) e3 h

section DblLemmas

variable (hF2 : FormEquivariant D.F) (FL : Form2) (hFL : FL = (2 : ℝ) • D.F) (m : ℕ)
  (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))

/-- A point of `Q` as a point of the doubled data's `Q` (same open set). -/
def toL {z : E7} (hz : z ∈ D.Qset) : (D.dblD FL hFL).Q := ⟨z, hz⟩

include hF2 hm in
theorem dbl_partner (z z' : D.Q) (hc : D.compat (D.qmk z) (D.qmk z')) :
    ∃ zL : (D.dblD FL hFL).Q, D.RelD m z z' zL ∧
      D.dbl FL hFL m (D.qmk z) (D.qmk z') = (D.dblD FL hFL).qmk zL := by
  have hc' : toE6.symm (D.base z') = sigma (toE6.symm (D.base z)) := hc
  obtain ⟨zL, hzL, h⟩ := D.relD_exists m hm z.2 z'.2 hc'
  exact ⟨D.toL FL hFL hzL, h, D.dbl_qmk hF2 FL hFL m (zL := D.toL FL hFL hzL) h⟩

include hF2 hm in
theorem dbl_proj' (p q : D.P) (hc : D.compat p q) :
    (D.dblD FL hFL).proj (D.dbl FL hFL m p q) = D.proj p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  obtain ⟨z', rfl⟩ := D.qmk_surjective q
  obtain ⟨zL, h, e⟩ := D.dbl_partner hF2 FL hFL m hm z z' hc
  rw [e, proj_mk, proj_mk]
  exact Subtype.ext (congrArg toE6.symm h.2.1)

include hF2 hm in
theorem dbl_surj' (x : (D.dblD FL hFL).P) :
    ∃ p q, D.compat p q ∧ D.dbl FL hFL m p q = x := by
  obtain ⟨zL, rfl⟩ := (D.dblD FL hFL).qmk_surjective x
  obtain ⟨z, hz, z', hz', h⟩ := D.relD_surj m hm zL.2
  refine ⟨D.qmk ⟨z, hz⟩, D.qmk ⟨z', hz'⟩, h.1, ?_⟩
  exact D.dbl_qmk hF2 FL hFL m (z := ⟨z, hz⟩) (z' := ⟨z', hz'⟩) (zL := zL) h

include hF2 hm in
theorem dbl_rot' (t : ℝ) (p q : D.P) (hc : D.compat p q) :
    (D.dblD FL hFL).rot t (D.dbl FL hFL m p q) = D.dbl FL hFL m (D.rot t p) q := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  obtain ⟨z', rfl⟩ := D.qmk_surjective q
  obtain ⟨zL, h, e⟩ := D.dbl_partner hF2 FL hFL m hm z z' hc
  rw [e, rot_mk, rot_mk]
  let zt : D.Q := ⟨(z : E7) + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩
  let zLt : (D.dblD FL hFL).Q :=
    ⟨(zL : E7) + t • engineA_ev, ((D.dblD FL hFL).Qset_add_ev zL t).2 zL.2⟩
  have h5 : D.dbl FL hFL m (D.qmk zt) (D.qmk z') = (D.dblD FL hFL).qmk zLt :=
    D.dbl_qmk hF2 FL hFL m (z := zt) (z' := z') (zL := zLt) (D.relD_rot m t h)
  exact h5.symm

include hF2 hm in
theorem dbl_eq' (p q p' q' : D.P) (hc : D.compat p q) (hc' : D.compat p' q') :
    D.dbl FL hFL m p q = D.dbl FL hFL m p' q' ↔ ∃ t, p' = D.rot t p ∧ q' = D.rot t q := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  obtain ⟨z', rfl⟩ := D.qmk_surjective q
  obtain ⟨w, rfl⟩ := D.qmk_surjective p'
  obtain ⟨w', rfl⟩ := D.qmk_surjective q'
  obtain ⟨zL, h, e⟩ := D.dbl_partner hF2 FL hFL m hm z z' hc
  obtain ⟨wL, h', e'⟩ := D.dbl_partner hF2 FL hFL m hm w w' hc'
  rw [e, e', (D.dblD FL hFL).qmk_eq_iff]
  constructor
  · intro hL
    obtain ⟨t, h1, h2⟩ := D.relD_eq hF2 FL hFL m h h' hL
    refine ⟨t, ?_, ?_⟩
    · rw [rot_mk]
      exact ((D.qmk_eq_iff (⟨(z : E7) + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩ : D.Q) w).2 h1).symm
    · rw [rot_mk]
      exact ((D.qmk_eq_iff (⟨(z' : E7) + t • engineA_ev, (D.Qset_add_ev z' t).2 z'.2⟩ : D.Q) w').2 h2).symm
  · rintro ⟨t, h1, h2⟩
    rw [rot_mk, D.qmk_eq_iff] at h1 h2
    have h3 : D.RelD m ((z : E7) + t • engineA_ev) ((z' : E7) + t • engineA_ev) zL :=
      D.relD_rot_diag m t h
    exact D.relD_congr hF2 FL hFL m (D.rel_symm h1) (D.rel_symm h2) h3 h'

end DblLemmas

end EngineAData


end EinsteinSmallDiameter.Construction.PrequantumCert
