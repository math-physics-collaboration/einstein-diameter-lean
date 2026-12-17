import EinsteinSmallDiameter.Construction.PrequantumEngineAForm
import EinsteinSmallDiameter.Construction.PrequantumEngineC
import EinsteinSmallDiameter.Construction.PrequantumLiftAux0
import EinsteinSmallDiameter.Construction.PrequantumLiftAux1
import EinsteinSmallDiameter.Construction.PrequantumLiftAux2

/-!
# Lifts of the generators of `Π` to the concrete bundle

On the bundle `P = Q/∼` of `PrequantumEngineAForm` (base point `o = ptO`), a point over `y` in piece `i` is the class
of "the path `o → b_i → y` with a phase". For `g ∈ Π` with `[o, g o] ⊂ H°` the lift `ĝ` sends it to the class of
"the path `o → g o → g b_i → g y`, same phase", rewritten in a piece `j ∋ g y` by a filling of the polygon
`o → g o → g b_i → g y → b_j → o` (`RelG`). This file states the facts needed, as lemmas, and proves
`exists_datum_with_lifts'` (the exact statement of `exists_datum_with_lifts`) from them.

Conventions: `Rel` and `RelG` add `+ plInt Σ / g_s` to the phase difference (`fib z' − fib z + ∫_Σ F'/g_s ∈ 2πℤ`)
for `∂Σ` = (path of the source) − (path of the target).
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

theorem engineL_seg_of_disc (hdisc : ∀ j, (discChain j).InHcirc) (j : Fin 30) {a b : H}
    (hT : (ptC2, a, b) ∈ discTris j) : SegInHcirc a b := by
  intro t h0 h1
  have hm : ((1:ℤ), (ptC2, a, b)) ∈ discChain j := by
    unfold discChain; exact List.mem_map.mpr ⟨_, hT, rfl⟩
  have := hdisc j _ hm
  refine this ⟨1 - t, t, by linarith, h0, by linarith, ?_⟩
  ext <;> simp [affComb] <;> ring

/-- **Lemma (segments of the generators).** `[ptO, g_i ptO] ⊂ H°` for every generator, when the relator discs lie in
`H°`. Proof plan: each generator occurs in some relator with a prefix `h ∈ Π` and exponent `+1`
(`relWord`: generators 0–6 open relators 0, 1, 3, 4, 5, 6, 29; generator 7 is the second letter of relator 22 after
`g₂`), so `h · [o, g_i o]` is an edge `[v_k, v_{k+1}]` of `loopPts (relWord j)`, contained in the triangle
`(ptC2, v_k, v_{k+1})` of `discChain j` (`s + t = 1` in `triSet`); apply `h⁻¹` (affine in the chart:
`actPihat_mfderiv`/`affComb_map`, and preserves `H°`: `Pihat_mapsTo_Hcirc`). -/
theorem engineL_seg_gen (hdisc : ∀ j, (discChain j).InHcirc) (i : Fin 8) :
    SegInHcirc ptO (piGen i ptO) := by
  have key : ∀ (j : Fin 30) (h : Equiv.Perm H), h ∈ Pi → (ptC2, h ptO, (h * piGen i) ptO) ∈ discTris j →
      SegInHcirc ptO (piGen i ptO) := by
    intro j h hh hm
    have := engineL_seg_act (Pi.inv_mem hh) (engineL_seg_of_disc hdisc j hm)
    simpa using this
  fin_cases i
  · exact key 0 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 1 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 3 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 4 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 5 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 6 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 29 1 (one_mem _) (by simp [discTris, loopPts, relWord])
  · exact key 22 (piGen 2) (piGen_mem 2) (by simp [discTris, loopPts, relWord])

/-- **Lemma (segments of inverses).** If `[o, g o] ⊂ H°` for `g ∈ Π` then `[o, g⁻¹ o] ⊂ H°`
(`o + t(g⁻¹o − o) = g⁻¹(g o + t(o − g o))`, `g` affine in the chart, `g⁻¹` preserves `H°`). -/
theorem engineL_seg_inv {g : Equiv.Perm H} (hg : g ∈ Pi) {o : H} (h : SegInHcirc o (g o)) :
    SegInHcirc o (g⁻¹ o) := by
  intro t h0 h1
  have h2 := h (1 - t) (by linarith) (by linarith)
  have h3 := Pihat_mapsTo_Hcirc (Pi_le_Pihat (Pi.inv_mem hg)) h2
  have h4 := Pi_isAff (Pi.inv_mem hg) o (g o) (g o) (1 - t) 0
  have e : (g⁻¹) (g o) = o := by simp
  rw [h4, e, engineL_aux_affComb_swap (g⁻¹ o) o, show (1:ℝ) - (1 - t) = t by ring] at h3
  exact h3


namespace EngineAData

variable (D : EngineAData)

/-- **Lemma (existence of twisted partners).** Proof plan: `y = base z ∈ B_i`; `g y ∈ H°`, choose `j` with
`toE6 (g y) ∈ B_j` (`hcover`) and `z' = sec j (toE6 (g y))`; a filling of the polygon
`o → g o → g b_i → g y → b_j → o` by `engineA_exists_apex` on the five segments
(`hs`; `g·[o, b_i]` from `D.hseg` and `g` affine preserving `H°`; `g·[b_i, y]` from the ball; `[g y, b_j]` and
`[o, b_j]` from ball `j` and `D.hseg`), cone chain as in `engineA_C_fill` (five triangles); phase: choose
`fib z' = fib z − plInt S / g_s` by adding a vertical translation (`sec` has phase `0`; use `z' + t ev`). -/
theorem relG_exists (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi) (hs : SegInHcirc D.o (g D.o))
    {z : E7} (hz : z ∈ D.Qset) : ∃ z' ∈ D.Qset, D.RelG g z z' := by
  set i := D.idx z with hi
  have hbz : D.base z ∈ Metric.ball (D.b i) (D.r i) := D.base_mem hz
  have hyU : toE6.symm (D.base z) ∈ Hcirc := D.base_mem_U6 hz
  have hgy : g (toE6.symm (D.base z)) ∈ Hcirc := Pihat_mapsTo_Hcirc (Pi_le_Pihat hg) hyU
  have hwU : toE6 (g (toE6.symm (D.base z))) ∈ engineA_U6 := by
    show toE6.symm (toE6 _) ∈ Hcirc
    simpa using hgy
  obtain ⟨j, hj⟩ := D.hcover _ hwU
  set w := toE6 (g (toE6.symm (D.base z))) with hw
  have hwsymm : toE6.symm w = g (toE6.symm (D.base z)) := by simp [hw]
  have hci : toE6 (D.pt i) ∈ Metric.ball (D.b i) (D.r i) := by simp [pt, (D.hr i).1]
  have hcj : toE6 (D.pt j) ∈ Metric.ball (D.b j) (D.r j) := by simp [pt, (D.hr j).1]
  have hyi : toE6 (toE6.symm (D.base z)) ∈ Metric.ball (D.b i) (D.r i) := by simpa using hbz
  have hwj : toE6 (toE6.symm w) ∈ Metric.ball (D.b j) (D.r j) := by simpa using hj
  obtain ⟨c, -, hc⟩ := engineA_exists_apex
    [(D.o, g D.o), (g D.o, g (D.pt i)), (g (D.pt i), g (toE6.symm (D.base z))),
      (g (toE6.symm (D.base z)), D.pt j), (D.o, D.pt j)]
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hs
      · exact engineL_seg_act hg (D.hseg i)
      · exact engineL_seg_act hg (engineA_seg_of_ball (D.hball i) hci hyi)
      · rw [← hwsymm]; exact engineA_seg_of_ball (D.hball j) hwj hcj
      · exact D.hseg j)
    isOpen_univ Set.univ_nonempty
  set S : Chain2 := [(1, c, D.o, g D.o), (1, c, g D.o, g (D.pt i)), (1, c, g (D.pt i), g (toE6.symm (D.base z))),
    (1, c, g (toE6.symm (D.base z)), D.pt j), (-1, c, D.o, D.pt j)] with hSdef
  have hS : S.InHcirc := by
    intro T hT
    simp only [hSdef, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact hc (D.o, g D.o) (by simp)
    · exact hc _ (by simp)
    · exact hc _ (by simp)
    · exact hc _ (by simp)
    · exact hc (D.o, D.pt j) (by simp)
  have hsec : D.sec j w ∈ D.W j := D.sec_mem hj
  set z' := D.sec j w + (D.fib z - plInt D.F S / D.gs) • engineA_ev with hz'
  have hzQ : z' ∈ D.Qset := (D.Qset_add_ev _ _).2 (Set.mem_iUnion.2 ⟨j, hsec⟩)
  have hidx : D.idx z' = j := by rw [hz', D.idx_add_ev, D.idx_eq hsec]
  have hbase : D.base z' = w := by rw [hz', D.base_add_ev, D.base_sec hj]
  have hfib : D.fib z' = D.fib z - plInt D.F S / D.gs := by
    rw [hz', D.fib_add_ev]
    have : D.fib (D.sec j w) = 0 := by simp [fib, sec, engineA_sndL]
    rw [this]; ring
  refine ⟨z', hzQ, ?_, S, hS, ?_, 0, ?_⟩
  · rw [hbase, hwsymm]
  · rw [hidx]
    exact engineL_Cg_fill _ _ _ _ _ _
  · rw [hfib]; simp

/-- **Lemma (twisted relation respects the identifications).** Proof plan: from fillings `S` of `Rel z w`, `S₁` of
`RelG z z'`, `S₂` of `RelG w w'` build `S₂ ++ (g•S) ++ S₁.neg`-type chain with the boundary of `C_{j j'}(g y)`
(chain algebra in the style of `engineA_C_move`, plus the push-forward `g•` of chains: edge coefficients transported
by `g`, `InHcirc` preserved, `plInt` preserved by `triInt_act hinv hg`). Phases add. -/
theorem relG_congr (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    {z w z' w' : E7} (hzw : D.Rel z w) (h1 : D.RelG g z z') (h2 : D.RelG g w w') : D.Rel z' w' := by
  obtain ⟨hb, S0, hS0, hbd0, n0, hn0⟩ := hzw
  obtain ⟨hb1, S1, hS1, hbd1, n1, hn1⟩ := h1
  obtain ⟨hb2, S2, hS2, hbd2, n2, hn2⟩ := h2
  have hbase : D.base z' = D.base w' := by
    apply toE6.symm.injective
    rw [hb1, hb2, hb]
  have hy : toE6.symm (D.base z) = toE6.symm (D.base w) := by rw [hb]
  refine ⟨hbase, S1.neg ++ S0.act g ++ S2, ?_, ?_, n2 - n1 + n0, ?_⟩
  · exact inHcirc_append (inHcirc_append (inHcirc_neg hS1) (engineL_inHcirc_act hg hS0)) hS2
  · rw [hb1] at *
    rw [← hy] at hbd2
    have e1 := engineA_sameBd_neg hbd1
    have e2 := engineL_sameBd_act g hbd0
    rw [engineL_act_C] at e2
    have e3 := engineA_sameBd_append (engineA_sameBd_append e1 e2) hbd2
    refine engineA_sameBd_trans e3 ?_
    rw [← hb] at *
    exact engineL_poly_congr _ _ _ _ _ _ _
  · rw [engineA_plInt_append, engineA_plInt_append, engineA_plInt_neg, engineL_plInt_act hinv hg]
    push_cast
    have : D.fib w' - D.fib z' + (-plInt D.F S1 + plInt D.F S0 + plInt D.F S2) / D.gs =
        (D.fib w' - D.fib w + plInt D.F S2 / D.gs) - (D.fib z' - D.fib z + plInt D.F S1 / D.gs)
          + (D.fib w - D.fib z + plInt D.F S0 / D.gs) := by ring
    rw [this, hn1, hn2, hn0]; ring

/-- **Lemma (inverse).** `RelG g z z' → RelG g⁻¹ z' z`: `C_{g⁻¹}(q, g w, p) ≡ −g⁻¹•C_g(p, w, q)` (the two polygons
cancel edge by edge), filling `(g⁻¹•S).neg`, `plInt` preserved by `triInt_act`. -/
theorem relG_inv (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi) {z z' : E7}
    (h : D.RelG g z z') : D.RelG g⁻¹ z' z := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  have hg' := Pi.inv_mem hg
  refine ⟨?_, (S.act g⁻¹).neg, inHcirc_neg (engineL_inHcirc_act hg' hS), ?_, -n, ?_⟩
  · rw [hb]; simp
  · have := engineA_sameBd_neg (engineL_sameBd_act g⁻¹ hbd)
    rw [hb]
    exact engineA_sameBd_trans (by simpa [engineL_act_neg] using this) (engineL_poly_inv _ _ _ _ _)
  · rw [engineA_plInt_neg, engineL_plInt_act hinv hg']
    push_cast
    have : D.fib z - D.fib z' + -plInt D.F S / D.gs = -(D.fib z' - D.fib z + plInt D.F S / D.gs) := by ring
    rw [this, hn]; ring

/-- **Lemma (twisted deck lemma, flat).** As `deck_flat`, for `RelG`: a map smooth near `z`, sending `z` to `z'`,
`RelG`-related near `z`, preserving `θ0` at `z`. Proof plan: `φ w = e(toE6 (g (toE6.symm (base_i w))) + τ_j,
fib w + (fib z' − fib z) + ψ(base_i w))` with `ψ(y) = (1/g_s)(L(A_{b_i}; y₀, y) − L(g^*A_{b_j}; y₀, y))`;
`g^*A_{b_j}` is a primitive of `g^*ω = ω` on `g⁻¹B_j` (affine change of variables in `poincareHomotopy`:
`poincareHomotopy_pullback_apply`); fillings move by `T(b_i, y, y₀) + g•T(g⁻¹b_j, …)` as in `deck_flat`
(`engineA_triInt_eq`, `triInt_act`); `θ0` invariance from `g_s Dψ(y₀) = A_{b_i}(y₀) − (g^*A_{b_j})(y₀)`. -/
theorem deckG_flat (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi) {z z' : E7}
    (hz : z ∈ D.Qset) (hz' : z' ∈ D.Qset) (h : D.RelG g z z') :
    ∃ φ : E7 → E7, ContDiffAt ℝ ∞ φ z ∧ φ z = z' ∧
      (∀ᶠ w in 𝓝 z, w ∈ D.Qset ∧ φ w ∈ D.Qset ∧ D.RelG g w (φ w)) ∧
      ∀ v : E7, D.θ0 z' ![fderiv ℝ φ z v] = D.θ0 z ![v] :=
  D.deckG_flat_aux hinv hg hz hz' h

open Classical in
/-- A chosen twisted partner on `Q` (`z` itself if none exists). -/
noncomputable def liftQ (g : Equiv.Perm H) (z : D.Q) : D.Q :=
  if h : ∃ z' : D.Q, D.RelG g z z' then h.choose else z

theorem liftQ_spec (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi) (hs : SegInHcirc D.o (g D.o))
    (z : D.Q) : D.RelG g z (D.liftQ g z) := by
  have h : ∃ z' : D.Q, D.RelG g z z' := by
    obtain ⟨z', hz', h⟩ := D.relG_exists hinv hg hs z.2
    exact ⟨⟨z', hz'⟩, h⟩
  rw [liftQ, dif_pos h]
  exact h.choose_spec

/-- **The lift of `g`** to `P`. -/
noncomputable def liftG (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) : D.P → D.P :=
  Quotient.lift (fun z : D.Q => D.qmk (D.liftQ g z)) (fun z w h => by
    rw [D.qmk_eq_iff]
    exact D.relG_congr hinv hg h (D.liftQ_spec hinv hg hs z) (D.liftQ_spec hinv hg hs w))

theorem liftG_qmk (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi) (hs : SegInHcirc D.o (g D.o))
    {z z' : D.Q} (h : D.RelG g z z') : D.liftG hinv hg hs (D.qmk z) = D.qmk z' := by
  show D.qmk (D.liftQ g z) = D.qmk z'
  rw [D.qmk_eq_iff]
  exact D.relG_congr hinv hg (D.rel_refl z) (D.liftQ_spec hinv hg hs z) h

/-- **Local form of the lift** near `z` (from `deckG_flat`): `liftG ∘ qmk = qmk ∘ Φ` near `z` for a smooth
`Φ : Q → Q` with `Φ z = liftQ g z` that preserves `θ0` at `z`. -/
theorem liftG_local (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (z : D.Q) :
    ∃ Φ : D.Q → D.Q, ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ z ∧ Φ z = D.liftQ g z ∧
      (∀ᶠ w in 𝓝 z, D.liftG hinv hg hs (D.qmk w) = D.qmk (Φ w)) ∧
      ∀ u : E7, D.θ0 (D.liftQ g z) ![(mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ z u : E7)] = D.θ0 z ![u] := by
  classical
  have hz' := D.liftQ_spec hinv hg hs z
  obtain ⟨φ, hφd, hφx, hev, hθ⟩ := D.deckG_flat hinv hg z.2 (D.liftQ g z).2 hz'
  let Φ : D.Q → D.Q := fun w => if h : φ w ∈ D.Qset then ⟨φ w, h⟩ else D.liftQ g z
  have hev' : ∀ᶠ w : D.Q in 𝓝 z, ∃ hφ : φ w ∈ D.Qset, D.RelG g w (φ w) := by
    have := (continuous_subtypeVal.continuousAt (x := z)).eventually hev
    filter_upwards [this] with w ⟨_, hφ, h⟩
    exact ⟨hφ, h⟩
  have hΦval : ∀ᶠ w : D.Q in 𝓝 z, (Subtype.val ∘ Φ) w = (φ ∘ Subtype.val) w := by
    filter_upwards [hev'] with w ⟨hφ, _⟩
    simp [Φ, hφ]
  have hΦx : Φ z = D.liftQ g z := by
    have : φ z ∈ D.Qset := hφx ▸ (D.liftQ g z).2
    simp only [Φ, this, dif_pos]
    exact Subtype.ext hφx
  have hφm : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (φ ∘ Subtype.val : D.Q → E7) z :=
    (hφd.contMDiffAt).comp z (contMDiff_subtypeVal.contMDiffAt)
  have hΦm : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ z :=
    (ContMDiffAt.subtypeVal_comp_iff D.Q Φ z).mp (hφm.congr_of_eventuallyEq hΦval)
  refine ⟨Φ, hΦm, hΦx, ?_, ?_⟩
  · filter_upwards [hev'] with w ⟨hφ, h⟩
    have : Φ w = ⟨φ w, hφ⟩ := by simp [Φ, hφ]
    rw [this]
    exact D.liftG_qmk hinv hg hs h
  · intro u
    have hdΦ : ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ z u : E7)) = fderiv ℝ φ z u := by
      have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := D.Q) (I := 𝓘(ℝ, E7))
        (J := 𝓘(ℝ, E7)) (f := Φ) (x := z) u
      have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := D.Q) (I := 𝓘(ℝ, E7))
        (J := 𝓘(ℝ, E7)) (f := φ) (x := z) u
      rw [← h1]
      have h3 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Subtype.val ∘ Φ) z u =
          mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (φ ∘ (Subtype.val : D.Q → E7)) z u :=
        DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) hΦval) u
      refine h3.trans (h2.trans ?_)
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hdΦ]
    exact hθ u

/-- **Lemma (smoothness of the lift).** From `deckG_flat` exactly as `proj_smooth`/`rot_smooth_joint` were derived
in `PrequantumEngineAForm` (`liftG ∘ qmk = qmk ∘ φ` near each point, `qmk` a surjective local diffeomorphism). -/
theorem liftG_contMDiff (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (D.liftG hinv hg hs) := by
  intro p
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  refine ((D.isLocalDiffeomorph_mk z).contMDiffAt_comp_iff (m := ∞) le_rfl).1 ?_
  obtain ⟨Φ, hΦ, -, hev, -⟩ := D.liftG_local hinv hg hs z
  have : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (D.qmk ∘ Φ) z := (D.contMDiff_mk _).comp z hΦ
  exact this.congr_of_eventuallyEq hev

/-- **Lemma (the lift preserves `θ`).** Pull back along `qmk` (injective): `qmk^* liftG^* θ = φ^* θ_Q = θ_Q` near
each point (`deckG_flat`, invariance at every point of a neighbourhood), as in the proof of `θ_rot`. -/
theorem liftG_theta (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) :
    TauCeti.SmoothForm.mpullback (D.liftG hinv hg hs) (D.liftG_contMDiff hinv hg hs) D.θ = D.θ := by
  have hθ : TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk D.θ = D.θQ := D.exists_θ.choose_spec
  have hθq : ∀ (z' : D.Q) (w : E7), D.θ.val (D.qmk z') ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk z' w] = D.θ0 z' ![w] := by
    intro z' w
    have h2 := TauCeti.SmoothForm.mpullback_apply_one D.qmk D.contMDiff_mk D.θ z' w
    have h3 := congrArg (fun form : TauCeti.SmoothForm 𝓘(ℝ, E7) D.Q ℝ 1 => form.val z' ![w]) hθ
    exact h2.symm.trans h3
  have hsurj : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk x) := fun x =>
    (D.isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) x).surjective
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  obtain ⟨Φ, hΦ, hΦx, hev, hθΦ⟩ := D.liftG_local hinv hg hs z
  obtain ⟨u, hu⟩ : ∃ u : E7, mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk z u = v 0 := hsurj z (v 0)
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have hlift : D.liftG hinv hg hs (D.qmk z) = D.qmk (Φ z) := hev.self_of_nhds
  have hcomp : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.liftG hinv hg hs) (D.qmk z) (v 0) =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk (Φ z) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ z u) := by
    have e1 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ((D.liftG hinv hg hs) ∘ D.qmk) z =
        mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.qmk ∘ Φ) z := Filter.EventuallyEq.mfderiv_eq hev
    have hd1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.liftG hinv hg hs) (D.qmk z) :=
      ((D.liftG_contMDiff hinv hg hs) _).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk z :=
      ((D.contMDiff_mk) z).mdifferentiableAt (by simp)
    have hd3 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk (Φ z) :=
      ((D.contMDiff_mk) _).mdifferentiableAt (by simp)
    have hd4 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ z := hΦ.mdifferentiableAt (by simp)
    rw [mfderiv_comp z hd1 hd2, mfderiv_comp z hd3 hd4] at e1
    rw [← hu]
    exact DFunLike.congr_fun e1 u
  have hL : (TauCeti.SmoothForm.mpullback (D.liftG hinv hg hs) (D.liftG_contMDiff hinv hg hs) D.θ).val
      (D.qmk z) v = D.θ0 z ![u] := by
    rw [TauCeti.SmoothForm.mpullback_apply]
    have : (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.liftG hinv hg hs) (D.qmk z) (v i)) =
        ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.liftG hinv hg hs) (D.qmk z) (v 0)] := by
      ext i; fin_cases i; rfl
    rw [this, hcomp, hlift, hθq (Φ z) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ z u : E7), hΦx]
    exact hθΦ u
  rw [hL]
  conv_rhs => rw [hv]
  rw [← hu, hθq z u]

theorem liftG_inv_apply (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (hs' : SegInHcirc D.o (g⁻¹ D.o)) (p : D.P) :
    D.liftG hinv (Pi.inv_mem hg) hs' (D.liftG hinv hg hs p) = p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  have h0 : D.RelG g z (D.liftQ g z) := D.liftQ_spec hinv hg hs z
  have h1 : D.liftG hinv hg hs (D.qmk z) = D.qmk (D.liftQ g z) := D.liftG_qmk hinv hg hs h0
  have h2 : D.liftG hinv (Pi.inv_mem hg) hs' (D.qmk (D.liftQ g z)) = D.qmk z :=
    D.liftG_qmk hinv (Pi.inv_mem hg) hs' (D.relG_inv hinv hg h0)
  rw [h1, h2]

theorem liftG_rot (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (t : ℝ) (p : D.P) :
    D.liftG hinv hg hs (D.rot t p) = D.rot t (D.liftG hinv hg hs p) := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  have h0 : D.RelG g z (D.liftQ g z) := D.liftQ_spec hinv hg hs z
  have h1 : D.liftG hinv hg hs (D.qmk z) = D.qmk (D.liftQ g z) := D.liftG_qmk hinv hg hs h0
  let zt : D.Q := ⟨z + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩
  let zt' : D.Q := ⟨(D.liftQ g z : E7) + t • engineA_ev, (D.Qset_add_ev _ t).2 (D.liftQ g z).2⟩
  have h2 : D.liftG hinv hg hs (D.qmk zt) = D.qmk zt' :=
    D.liftG_qmk (z := zt) (z' := zt') hinv hg hs (D.relG_add_ev t h0)
  rw [rot_mk, h1, rot_mk]
  exact h2

theorem liftG_proj (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (p : D.P) :
    (D.proj (D.liftG hinv hg hs p) : H) = g (D.proj p : H) := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  rw [D.liftG_qmk hinv hg hs (D.liftQ_spec hinv hg hs z), proj_mk, proj_mk]
  exact (D.liftQ_spec hinv hg hs z).1

theorem liftG_inv_apply' (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (hs' : SegInHcirc D.o (g⁻¹ D.o)) (p : D.P) :
    D.liftG hinv hg hs (D.liftG hinv (Pi.inv_mem hg) hs' p) = p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  have h0 : D.RelG g⁻¹ z (D.liftQ g⁻¹ z) := D.liftQ_spec hinv (Pi.inv_mem hg) hs' z
  have h1 : D.liftG hinv (Pi.inv_mem hg) hs' (D.qmk z) = D.qmk (D.liftQ g⁻¹ z) :=
    D.liftG_qmk hinv (Pi.inv_mem hg) hs' h0
  have h0' := D.relG_inv hinv (Pi.inv_mem hg) h0
  rw [inv_inv] at h0'
  have h2 : D.liftG hinv hg hs (D.qmk (D.liftQ g⁻¹ z)) = D.qmk z := D.liftG_qmk hinv hg hs h0'
  rw [h1, h2]

/-- The lift as a diffeomorphism of the total space of the datum. -/
noncomputable def liftDiff (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (hs' : SegInHcirc D.o (g⁻¹ D.o)) : TotDiff D.datum where
  toEquiv :=
    { toFun := D.liftG hinv hg hs
      invFun := D.liftG hinv (Pi.inv_mem hg) hs'
      left_inv := D.liftG_inv_apply hinv hg hs hs'
      right_inv := D.liftG_inv_apply' hinv hg hs hs' }
  contMDiff_toFun := D.liftG_contMDiff hinv hg hs
  contMDiff_invFun := D.liftG_contMDiff hinv (Pi.inv_mem hg) hs'

theorem liftDiff_mem (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi)
    (hs : SegInHcirc D.o (g D.o)) (hs' : SegInHcirc D.o (g⁻¹ D.o)) :
    D.liftDiff hinv hg hs hs' ∈ ThetaLifts D.datum := by
  refine ⟨D.liftG_theta hinv hg hs, fun t p => D.liftG_rot hinv hg hs t p,
    actPihat ⟨g, Pi_le_Pihat hg⟩, fun p => Subtype.ext ?_⟩
  exact D.liftG_proj hinv hg hs p

/-- The lifts of the eight generators. -/
noncomputable def liftFam (hinv : FormPiInvariant D.F) (ho : D.o = ptO)
    (hdisc : ∀ j, (discChain j).InHcirc) (i : Fin 8) : TotDiff D.datum :=
  D.liftDiff hinv (piGen_mem i) (ho ▸ engineL_seg_gen hdisc i)
    (ho ▸ engineL_seg_inv (piGen_mem i) (engineL_seg_gen hdisc i))

/-- The lift of one letter `g_i^{±1}` is `liftG` of the corresponding element of `Π`. -/
theorem liftFam_letter (hinv : FormPiInvariant D.F) (ho : D.o = ptO)
    (hdisc : ∀ j, (discChain j).InHcirc) (i : Fin 8) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ (g : Equiv.Perm H) (hg : g ∈ Pi) (hs : SegInHcirc D.o (g D.o)), piGen i ^ e = g ∧
      ∀ p : D.P, ((D.liftFam hinv ho hdisc i) ^ e) p = D.liftG hinv hg hs p := by
  rcases he with rfl | rfl
  · exact ⟨piGen i, piGen_mem i, ho ▸ engineL_seg_gen hdisc i, by simp, fun p => by simp; rfl⟩
  · exact ⟨(piGen i)⁻¹, Pi.inv_mem (piGen_mem i),
      ho ▸ engineL_seg_inv (piGen_mem i) (engineL_seg_gen hdisc i), by simp, fun p => by simp; rfl⟩

/-- **Relator induction.** The lifted word applied to a point of `P` is the point reached by the twisted relation
along the polygon of the word (`RelW`); the last letter acts first. -/
theorem liftFam_word (hinv : FormPiInvariant D.F) (ho : D.o = ptO)
    (hdisc : ∀ j, (discChain j).InHcirc) (w : List (Fin 8 × ℤ)) (hw : ∀ x ∈ w, x.2 = 1 ∨ x.2 = -1) :
    ∀ z : D.Q, ∃ z2 : D.Q, (evalWord (D.liftFam hinv ho hdisc) w) (D.qmk z) = D.qmk z2 ∧ D.RelW w z z2 := by
  induction w using List.reverseRecOn with
  | nil => intro z; exact ⟨z, rfl, D.relW_nil z⟩
  | append_singleton w x ih =>
    intro z
    have hw' : ∀ y ∈ w, y.2 = 1 ∨ y.2 = -1 := fun y hy => hw y (by simp [hy])
    have hx : x.2 = 1 ∨ x.2 = -1 := hw x (by simp)
    obtain ⟨g, hg, hs, hgx, hl⟩ := D.liftFam_letter hinv ho hdisc x.1 hx
    have h1 : D.RelG g z (D.liftQ g z) := D.liftQ_spec hinv hg hs z
    obtain ⟨z2, hz2, hrel⟩ := ih hw' (D.liftQ g z)
    refine ⟨z2, ?_, D.relW_step hinv ho hgx h1 hrel⟩
    have : evalWord (D.liftFam hinv ho hdisc) (w ++ [x]) =
        evalWord (D.liftFam hinv ho hdisc) w * (D.liftFam hinv ho hdisc x.1) ^ x.2 := by
      simp [evalWord]
    rw [this]
    show (evalWord (D.liftFam hinv ho hdisc) w) (((D.liftFam hinv ho hdisc x.1) ^ x.2) (D.qmk z)) = _
    rw [hl, D.liftG_qmk hinv hg hs h1, hz2]


/-- **Lemma (relator values).** Every relator word in the lifts is the rotation by
`s · (1/g_s) ∫_{D_j} F'` for one global sign `s`.

Statement: the lifted word applied to a point (path `γ` from `o`, phase `t`) is the point with path
`[o, g₁ o] · g₁[o, g₂ o] · … · γ` (letters with exponent `−1` contribute `h[o, g⁻¹ o]`: `liftDiff` of `g` has inverse
the lift of `g⁻¹`) and the same phase; this path is the polygon `loopPts (relWord j)` (a loop at `o`, the relator is
`1` in `Π`) followed by `γ`, and `discChain j ⊂ H°` (`hdisc`) fills the polygon, so the phase changes by
`−(1/g_s) ∫_{D_j} F'` (with the conventions of `Rel`: `s = −1`; the statement allows either sign).
Proof plan: a generalised twisted relation along a PL polygon (list of vertices from `o`), its composition rule
(concatenation of polygons, chain algebra and `triInt_act`), and `evalWord` unfolded on the 30 explicit words. -/
theorem liftFam_relators (hinv : FormPiInvariant D.F) (ho : D.o = ptO)
    (hdisc : ∀ j, (discChain j).InHcirc) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, evalWord (D.liftFam hinv ho hdisc) (relWord j) =
      engineB_rotDiff D.datum (s * plInt D.F (discChain j) / D.gs) := by
  refine ⟨-1, Or.inr rfl, fun j => ?_⟩
  ext p
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  obtain ⟨z2, hz2, hb, S, hS, hbd, n, hn⟩ := D.liftFam_word hinv ho hdisc (relWord j) (relWord_exp_pm_one j) z
  rw [relators_trivial] at hb hbd
  set t : ℝ := -1 * plInt D.F (discChain j) / D.gs with ht
  show (evalWord (D.liftFam hinv ho hdisc) (relWord j)) (D.qmk z) = D.rot t (D.qmk z)
  rw [hz2, rot_mk]
  refine (D.qmk_eq_iff z2 ⟨(z : E7) + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩).2 ?_
  set z' : D.Q := ⟨(z : E7) + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩ with hz'
  have hbase : D.base z2 = D.base z := by
    apply toE6.symm.injective
    rw [hb]; rfl
  have hidx : D.idx (z' : E7) = D.idx z := D.idx_add_ev _ _
  have hbase' : D.base (z' : E7) = D.base z := D.base_add_ev _ _
  refine ⟨by rw [hbase, hbase'], (discChain j) ++ S.neg, inHcirc_append (hdisc j) (inHcirc_neg hS), ?_, -n, ?_⟩
  · intro x y
    have hb' : toE6.symm (D.base (z2 : E7)) = toE6.symm (D.base (z : E7)) := by rw [hb]; rfl
    have hd := engineL_Loop_apex ptC2 D.o (relWord j) 1 x y
    simp only [relators_trivial, one_mul, Equiv.Perm.coe_one, id, sub_self, add_zero, sub_zero, zero_sub] at hd
    have hd' : (discChain j).edgeCoeff x y = (engineL_Loop D.o 1 (relWord j)).edgeCoeff x y := by
      rw [engineL_discChain]; linarith
    have hCs := engineA_C_symm D.o (D.pt (D.idx (z : E7))) (toE6.symm (D.base (z : E7))) (D.pt (D.idx (z2 : E7))) x y
    rw [engineA_edgeCoeff_neg] at hCs
    have hcone := engineL_Cg_one D.o (D.pt (D.idx (z : E7))) (toE6.symm (D.base (z : E7))) (D.pt (D.idx (z2 : E7))) x y
    have hS' := hbd x y
    rw [engineA_edgeCoeff_append] at hS'
    rw [hb', show D.idx (z' : E7) = D.idx (z : E7) from hidx, engineA_edgeCoeff_append, engineA_edgeCoeff_neg]
    linarith
  · rw [engineA_plInt_append, engineA_plInt_neg]
    have hf : D.fib (z' : E7) = D.fib (z : E7) + t := D.fib_add_ev _ _
    have : D.fib (z' : E7) - D.fib (z2 : E7) + (plInt D.F (discChain j) + -plInt D.F S) / D.gs =
        -(D.fib (z2 : E7) - D.fib (z : E7) + plInt D.F S / D.gs) + (t + plInt D.F (discChain j) / D.gs) := by
      rw [hf]; ring
    rw [this, hn, ht]
    push_cast
    ring

end EngineAData

/-- **Lemma B, existence form** (exact statement of `exists_datum_with_lifts`), from the lemmas of this file. -/
theorem exists_datum_with_lifts' {gs : ℝ} (hgs : 0 < gs) (F' : Form2)
    (hclosed : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0) (hinv : FormPiInvariant F')
    (hint : ∀ S : Chain2, S.IsClosed → S.InHcirc → ∃ n : ℤ, plInt F' S = 2 * Real.pi * gs * n)
    (hdisc : ∀ j, (discChain j).InHcirc) :
    ∃ D : TrivDatum gs F', ∃ f : Fin 8 → TotDiff D, (∀ i, f i ∈ ThetaLifts D) ∧
      (∀ i p, D.proj (f i p) = actPi (piGenSub i) (D.proj p)) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, evalWord f (relWord j) =
        engineB_rotDiff D (s * plInt F' (discChain j) / gs) := by
  obtain ⟨b, r, ho, hr, hball, hseg, hcover⟩ := engineA_exists_cover
  let DA : EngineAData := ⟨gs, F', hgs, hclosed, hint, ptO, b, r, ho, hr, hball, hseg, hcover⟩
  obtain ⟨s, hs, hrel⟩ := DA.liftFam_relators hinv rfl hdisc
  refine ⟨DA.datum, DA.liftFam hinv rfl hdisc, fun i => DA.liftDiff_mem hinv _ _ _, fun i p => ?_, s, hs, hrel⟩
  exact Subtype.ext (DA.liftG_proj hinv (piGen_mem i) (engineL_seg_gen hdisc i) p)

end EinsteinSmallDiameter.Construction.PrequantumCert
