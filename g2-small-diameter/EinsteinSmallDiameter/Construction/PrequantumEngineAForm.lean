import EinsteinSmallDiameter.Construction.PrequantumEngineADeck
import EinsteinSmallDiameter.Construction.PrequantumEngineAFormAuxTheta
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Lemma A, the total space `P = Q/∼`, the maps, the connection, and the assembly

`P` carries the charts pushed forward along the local homeomorphism `mk : Q → P`
(`IsLocalHomeomorph.chartedSpaceOfRightInverse` with the right inverse `Quotient.out`), which form a smooth manifold
modelled on `E7` (Tau Ceti `IsLocalHomeomorph.isManifold_chartedSpaceOfRightInverse`, input: the deck lemma).
`prequantisation_exists'` assembles the `TrivDatum` from the lemmas of this file and of the previous ones.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

namespace EngineAData

variable (D : EngineAData)

/-- The total space `P = Q/∼`. -/
def P : Type := Quotient D.setoid

instance : TopologicalSpace D.P := inferInstanceAs (TopologicalSpace (Quotient D.setoid))

/-- The quotient map `Q → P`. -/
def qmk : D.Q → D.P := Quotient.mk D.setoid

theorem qmk_surjective : Function.Surjective D.qmk := Quotient.mk_surjective

theorem qmk_eq_iff (z w : D.Q) : D.qmk z = D.qmk w ↔ D.Rel z w := Quotient.eq (r := D.setoid)

/-- `E7 ≃ E6 × ℝ`: a point is recovered from its two components. -/
theorem e67_fst_snd (x : E7) : engineA_e67 (engineA_fstL x, engineA_sndL x) = x := by
  have : (engineA_fstL x, engineA_sndL x) = engineA_e67.symm x := rfl
  rw [this]; exact engineA_e67.apply_symm_apply x

/-- Related points of `Q` in the same piece with the same phase coincide. -/
theorem inj_of_rel {x x' : E7} (hx : x ∈ D.Qset) (hx' : x' ∈ D.Qset) (h : D.Rel x x')
    (hi : D.idx x = D.idx x') (hf : D.fib x = D.fib x') : x = x' := by
  have hb := h.1
  simp only [base, hi] at hb
  have h1 : engineA_fstL x = engineA_fstL x' := sub_left_injective hb
  have h2 : engineA_sndL x = engineA_sndL x' := hf
  rw [← e67_fst_snd x, ← e67_fst_snd x', h1, h2]

/-- The quotient map `Q → Q/∼` is open (saturations of open sets are open, via `deck_flat`). -/
theorem isOpenMap_qmk : IsOpenMap D.qmk := by
  intro V hV
  have hq : Topology.IsQuotientMap D.qmk := isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage, isOpen_iff_mem_nhds]
  rintro w ⟨z, hzV, hz⟩
  have hr : D.Rel w z := (D.qmk_eq_iff w z).1 hz.symm
  obtain ⟨φ0, hφ0, hwz, hev, -⟩ := D.deck_flat w.2 z.2 hr
  have hV' : IsOpen (Subtype.val '' V : Set E7) := D.isOpen_Qset.isOpenMap_subtypeVal V hV
  have hmem : φ0 (w : E7) ∈ (Subtype.val '' V : Set E7) := ⟨z, hzV, hwz.symm⟩
  have h1 : ∀ᶠ x in 𝓝 (w : E7), φ0 x ∈ (Subtype.val '' V : Set E7) :=
    hφ0.continuousAt.eventually (hV'.mem_nhds hmem)
  have h2 := (h1.and hev)
  have h3 : ∀ᶠ x : D.Q in 𝓝 w, φ0 (x : E7) ∈ (Subtype.val '' V : Set E7) ∧
      ((x : E7) ∈ D.Qset ∧ φ0 (x : E7) ∈ D.Qset ∧ D.Rel (x : E7) (φ0 (x : E7))) :=
    continuous_subtypeVal.continuousAt.eventually h2
  filter_upwards [h3] with x hx
  obtain ⟨⟨v, hv, hvx⟩, -, -, hrel⟩ := hx
  refine ⟨v, hv, ?_⟩
  rw [D.qmk_eq_iff]
  show D.Rel (v : E7) (x : E7)
  rw [hvx]; exact D.rel_symm hrel

/-- `qmk` is injective on a neighbourhood of every point (same piece, phases within `π`). -/
theorem locInj_qmk (z : D.Q) : ∃ U : Set D.Q, IsOpen U ∧ z ∈ U ∧ U.InjOn D.qmk := by
  refine ⟨{x : D.Q | (x : E7) ∈ D.W (D.idx z) ∧ |D.fib x - D.fib z| < Real.pi}, ?_, ⟨D.mem_W_idx z.2, by simp [Real.pi_pos]⟩, ?_⟩
  · have e : {x : D.Q | (x : E7) ∈ D.W (D.idx z) ∧ |D.fib x - D.fib z| < Real.pi} =
        (Subtype.val ⁻¹' D.W (D.idx z)) ∩ {x : D.Q | |D.fib x - D.fib z| < Real.pi} := rfl
    rw [e]
    refine IsOpen.inter ?_ ?_
    · exact (D.isOpen_W _).preimage continuous_subtypeVal
    · have hc : Continuous fun x : D.Q => D.fib x := engineA_sndL.continuous.comp continuous_subtypeVal
      exact isOpen_lt (continuous_abs.comp (hc.sub continuous_const)) continuous_const
  · rintro x ⟨hxW, hx⟩ x' ⟨hxW', hx'⟩ hqq
    have hr : D.Rel x x' := (D.qmk_eq_iff x x').1 hqq
    have hi : D.idx x = D.idx x' := by rw [D.idx_eq hxW, D.idx_eq hxW']
    obtain ⟨n, hn⟩ := D.rel_same_piece hr hi
    have hlt : |D.fib x' - D.fib x| < 2 * Real.pi := by
      have := abs_sub_lt_iff.mp hx
      have := abs_sub_lt_iff.mp hx'
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    rw [hn, abs_lt] at hlt
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    rw [hn0] at hn
    apply Subtype.ext
    exact D.inj_of_rel x.2 x'.2 hr hi (by simpa using (sub_eq_zero.mp (by simpa using hn)).symm)

/-- **Lemma (`mk` is a local homeomorphism).** Proof plan: `isLocalHomeomorph_iff_isOpenEmbedding_restrict`.
Openness of `mk` (`isOpenMap_iff` for quotients: `QuotientMap`/`Topology.IsQuotientMap.isOpenMap_iff`): the
saturation of an open `U ⊆ Q` is open, since near a point `w ∼ z ∈ U` the deck map `φ` from `w` to `z`
(`deck_flat` applied to `rel_symm`) is continuous with `φ w = z` and `w' ∼ φ w'`. Injectivity of `mk` on
`W i ∩ {|fib − fib z| < π}`: `rel_same_piece` gives `fib w' − fib w ∈ 2πℤ` and `|·| < 2π`, and `base` agrees, so
`fstL`, `sndL` agree and `w = w'` (`engineA_e67` injective). -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph D.qmk := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  obtain ⟨U, hU, hzU, hinj⟩ := D.locInj_qmk z
  refine ⟨U, hU.mem_nhds hzU, ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_quotient_mk'.comp continuous_subtypeVal)
  · intro a b hab
    exact Subtype.ext (hinj a.2 b.2 hab)
  · intro V hV
    have : IsOpen (Subtype.val '' V : Set D.Q) := hU.isOpenMap_subtypeVal V hV
    have h2 := D.isOpenMap_qmk _ this
    convert h2 using 1
    ext p; simp [Set.domRestrict]

theorem qmk_rightInverse : Function.RightInverse (Quotient.out : D.P → D.Q) D.qmk :=
  fun p => Quotient.out_eq p

/-- The charts of `P`: local inverses of `mk` followed by the identity chart of `Q ⊆ E7`. -/
noncomputable instance : ChartedSpace E7 D.P :=
  D.isLocalHomeomorph_mk.chartedSpaceOfRightInverse D.qmk_rightInverse

/-- **Lemma (deck lemma, manifold form).** From `deck_flat`: restrict the flat map to the open subset `Q`
(`ContDiffAt.contMDiffAt` and `Opens` charts: `contMDiffAt_subtype_iff`-type lemmas), `mk ∘ φ = mk` near `z` by
`mk_eq_iff`. -/
theorem deck (z w : D.Q) (h : D.qmk z = D.qmk w) :
    ∃ φ : D.Q → D.Q, ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ φ z ∧ φ z = w ∧ D.qmk ∘ φ =ᶠ[𝓝 z] D.qmk := by
  classical
  obtain ⟨φ0, hφ0, hz0, hev, -⟩ := D.deck_flat z.2 w.2 ((D.qmk_eq_iff z w).1 h)
  have hev' : ∀ᶠ x : D.Q in 𝓝 z, (x : E7) ∈ D.Qset ∧ φ0 (x : E7) ∈ D.Qset ∧ D.Rel (x : E7) (φ0 (x : E7)) :=
    continuous_subtypeVal.continuousAt.eventually hev
  let φ : D.Q → D.Q := fun x => if hx : φ0 x ∈ D.Qset then ⟨φ0 x, hx⟩ else w
  have hval : (fun x => (φ x : E7)) =ᶠ[𝓝 z] φ0 ∘ Subtype.val := by
    filter_upwards [hev'] with x hx
    simp [φ, hx.2.1]
  have hzφ : φ z = w := by
    simp only [φ]
    rw [dif_pos (by rw [hz0]; exact w.2)]
    exact Subtype.ext hz0
  refine ⟨φ, ?_, hzφ, ?_⟩
  · have hc : ContinuousAt φ z := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      refine ContinuousAt.congr ?_ hval.symm
      exact hφ0.continuousAt.comp continuous_subtypeVal.continuousAt
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Subtype.val : D.Q → E7) (φ z) :=
      TauCeti.isLocalDiffeomorph_subtype_val _
    refine ContMDiffWithinAt.of_comp_isLocalDiffeomorph (s := Set.univ) hloc hc.continuousWithinAt ?_
    rw [contMDiffWithinAt_univ]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hval
    exact (contMDiffAt_subtype_iff.mpr hφ0.contMDiffAt)
  · filter_upwards [hev'] with x hx
    have hφx : φ x = ⟨φ0 x, hx.2.1⟩ := by simp [φ, hx.2.1]
    show D.qmk (φ x) = D.qmk x
    rw [hφx, D.qmk_eq_iff]
    exact D.rel_symm hx.2.2

instance : IsManifold 𝓘(ℝ, E7) ∞ D.P :=
  D.isLocalHomeomorph_mk.isManifold_chartedSpaceOfRightInverse D.qmk_rightInverse D.deck

theorem isLocalDiffeomorph_mk : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ D.qmk :=
  D.isLocalHomeomorph_mk.isLocalDiffeomorph_chartedSpaceOfRightInverse D.qmk_rightInverse D.deck

theorem contMDiff_mk : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ D.qmk :=
  D.isLocalHomeomorph_mk.contMDiff_chartedSpaceOfRightInverse D.qmk_rightInverse D.deck

/-- `base` is continuous on `Q`. -/
theorem continuousAt_base (z : D.Q) : ContinuousAt (fun a : D.Q => D.base a) z := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp z.2
  have hW : ∀ᶠ a : D.Q in 𝓝 z, (a : E7) ∈ D.W i :=
    (continuous_subtypeVal.continuousAt.eventually ((D.isOpen_W i).mem_nhds hi))
  refine ContinuousAt.congr ?_ (hW.mono fun a ha => (D.base_eq_baseL ha).symm)
  exact (D.baseL_contDiff i).continuous.continuousAt.comp continuous_subtypeVal.continuousAt

/-- Converse of `rel_same_piece`: same base, same piece, phases differing by `2πn` are related. -/
theorem rel_of_same_piece {z z' : E7} (hb : D.base z = D.base z') (hi : D.idx z = D.idx z') (n : ℤ)
    (hn : D.fib z' - D.fib z = 2 * Real.pi * n) : D.Rel z z' := by
  refine ⟨hb, [], fun T hT => by simp at hT, ?_, n, ?_⟩
  · intro x y
    rw [engineA_edgeCoeff_nil, ← hi, engineA_C_self_closed]
  · rw [plInt_nil, zero_div, add_zero]; exact hn

/-- Non-related points of `Q` have neighbourhoods with no related pair across. -/
theorem eventually_not_rel (x y : D.Q) (h : ¬ D.Rel x y) :
    ∀ᶠ p in 𝓝 (x, y), ¬ D.Rel (p.1 : E7) (p.2 : E7) := by
  classical
  by_cases hb : D.base x = D.base y
  · set i := D.idx x with hi
    set j := D.idx y with hj
    have hbx : D.base x ∈ Metric.ball (D.b i) (D.r i) := D.base_mem x.2
    have hby : D.base x ∈ Metric.ball (D.b j) (D.r j) := by rw [hb]; exact D.base_mem y.2
    obtain ⟨S, hS, hbd⟩ := D.exists_filling hbx hby
    set x₁ : E7 := engineA_e67 (engineA_fstL y, D.fib x - plInt D.F S / D.gs) with hx₁
    have hyW : (y : E7) ∈ D.W j := D.mem_W_idx y.2
    have hx₁W : x₁ ∈ D.W j := by
      show engineA_fstL x₁ - D.τ j ∈ Metric.ball (D.b j) (D.r j)
      rw [hx₁, fstL_e67]; exact hyW
    have hx₁Q : x₁ ∈ D.Qset := Set.mem_iUnion.2 ⟨j, hx₁W⟩
    have hidx₁ : D.idx x₁ = j := D.idx_eq hx₁W
    have hbase₁ : D.base x₁ = D.base y := by
      rw [D.base_eq_baseL hx₁W, D.base_eq_baseL hyW, baseL, baseL, hx₁, fstL_e67]
    have hfib₁ : D.fib x₁ = D.fib x - plInt D.F S / D.gs := by
      simp [fib, hx₁, sndL_e67]
    have hrel₁ : D.Rel x x₁ := by
      refine ⟨hb.trans hbase₁.symm, S, hS, ?_, 0, ?_⟩
      · rw [hidx₁]
        exact hbd
      · rw [hfib₁]; push_cast; ring
    -- the phase gap between `x₁` and `y` is not in `2πℤ`
    have hgap : ∀ n : ℤ, D.fib y - D.fib x₁ ≠ 2 * Real.pi * n := by
      intro n hn
      exact h (D.rel_trans hrel₁ (D.rel_of_same_piece hbase₁ (by rw [hidx₁]) n hn))
    set d := D.fib y - D.fib x₁ with hd
    have hpi : 0 < 2 * Real.pi := by positivity
    set n0 : ℤ := ⌊d / (2 * Real.pi)⌋ with hn0
    have hlo : 2 * Real.pi * n0 < d := by
      have h1 : (n0 : ℝ) ≤ d / (2 * Real.pi) := Int.floor_le _
      have h2 : (n0 : ℝ) ≠ d / (2 * Real.pi) := fun e => hgap n0 (by field_simp at e; linarith)
      have h3 := lt_of_le_of_ne h1 h2
      rw [lt_div_iff₀ hpi] at h3; linarith
    have hhi : d < 2 * Real.pi * (n0 + 1) := by
      have h1 : d / (2 * Real.pi) < (n0 : ℝ) + 1 := Int.lt_floor_add_one _
      rw [div_lt_iff₀ hpi] at h1; linarith
    obtain ⟨φ0, hφ0, hφx, hev, -⟩ := D.deck_flat x.2 hx₁Q hrel₁
    have hv1 : Continuous fun p : D.Q × D.Q => (p.1 : E7) := continuous_subtypeVal.comp continuous_fst
    have e1 : ∀ᶠ p : D.Q × D.Q in 𝓝 (x, y),
        (p.1 : E7) ∈ D.Qset ∧ φ0 (p.1 : E7) ∈ D.Qset ∧ D.Rel (p.1 : E7) (φ0 (p.1 : E7)) :=
      (hv1.tendsto (x, y)).eventually hev
    have e2 : ∀ᶠ p : D.Q × D.Q in 𝓝 (x, y), φ0 (p.1 : E7) ∈ D.W j := by
      have : ContinuousAt (fun p : D.Q × D.Q => φ0 (p.1 : E7)) (x, y) :=
        hφ0.continuousAt.comp_of_eq hv1.continuousAt rfl
      exact this.eventually ((D.isOpen_W j).mem_nhds (by rw [← hφx] at hx₁W; exact hx₁W))
    have e3 : ∀ᶠ p : D.Q × D.Q in 𝓝 (x, y), (p.2 : E7) ∈ D.W j :=
      (continuous_subtypeVal.comp continuous_snd).continuousAt.eventually
        ((D.isOpen_W j).mem_nhds hyW)
    have e4 : ∀ᶠ p : D.Q × D.Q in 𝓝 (x, y),
        D.fib (p.2 : E7) - D.fib (φ0 (p.1 : E7)) ∈ Set.Ioo (2 * Real.pi * n0) (2 * Real.pi * (n0 + 1)) := by
      have hc : ContinuousAt (fun p : D.Q × D.Q => D.fib (p.2 : E7) - D.fib (φ0 (p.1 : E7))) (x, y) := by
        have c1 : ContinuousAt (fun p : D.Q × D.Q => D.fib (p.2 : E7)) (x, y) :=
          (engineA_sndL.continuous.comp (continuous_subtypeVal.comp continuous_snd)).continuousAt
        have c2 : ContinuousAt (fun p : D.Q × D.Q => D.fib (φ0 (p.1 : E7))) (x, y) :=
          engineA_sndL.continuous.continuousAt.comp
            (hφ0.continuousAt.comp_of_eq hv1.continuousAt rfl)
        exact c1.sub c2
      refine hc.eventually (isOpen_Ioo.mem_nhds ?_)
      have hmem : D.fib (y : E7) - D.fib (φ0 (x : E7)) ∈
          Set.Ioo (2 * Real.pi * n0) (2 * Real.pi * (n0 + 1)) := by
        rw [hφx]; exact ⟨hlo, hhi⟩
      exact hmem
    filter_upwards [e1, e2, e3, e4] with p h1 h2 h3 h4 hr
    have hr2 : D.Rel (φ0 (p.1 : E7)) (p.2 : E7) := D.rel_trans (D.rel_symm h1.2.2) hr
    have hi2 : D.idx (φ0 (p.1 : E7)) = D.idx (p.2 : E7) := by rw [D.idx_eq h2, D.idx_eq h3]
    obtain ⟨m, hm⟩ := D.rel_same_piece hr2 hi2
    obtain ⟨hl, hh⟩ := h4
    rw [hm] at hl hh
    have hl' : (n0 : ℝ) < m := by nlinarith
    have hh' : (m : ℝ) < n0 + 1 := by nlinarith
    have : n0 < m := by exact_mod_cast hl'
    have : m < n0 + 1 := by exact_mod_cast hh'
    omega
  · have hne : (fun p : D.Q × D.Q => D.base (p.1 : E7) - D.base (p.2 : E7)) (x, y) ≠ 0 :=
      sub_ne_zero.mpr hb
    have hc : ContinuousAt (fun p : D.Q × D.Q => D.base (p.1 : E7) - D.base (p.2 : E7)) (x, y) :=
      (((continuous_iff_continuousAt.2 D.continuousAt_base).comp continuous_fst).sub
        ((continuous_iff_continuousAt.2 D.continuousAt_base).comp continuous_snd)).continuousAt
    filter_upwards [hc.eventually_ne hne] with p hp hr
    exact hp (sub_eq_zero.mpr hr.1)

/-- **Lemma (Hausdorff).** Points with different `proj` are separated by `proj` (continuous to the
Hausdorff `H°`); two points over the same point are `mk z`, `mk w` with `z, w` in one piece (`fibre_orbit` below,
`idx_add_ev`) and `fib w − fib z ∉ 2πℤ`; the images of small balls around `z`, `w` inside `W i` are disjoint by
`rel_same_piece`. -/
instance t2 : T2Space D.P := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x, rfl⟩ := D.qmk_surjective p
  obtain ⟨y, rfl⟩ := D.qmk_surjective q
  have hnr : ¬ D.Rel x y := fun h => hpq ((D.qmk_eq_iff x y).2 h)
  have hev : {p : D.Q × D.Q | ¬ D.Rel (p.1 : E7) (p.2 : E7)} ∈ 𝓝 (x, y) := D.eventually_not_rel x y hnr
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨u', hu'u, hu'o, hxu'⟩ := mem_nhds_iff.1 hu
  obtain ⟨v', hv'v, hv'o, hyv'⟩ := mem_nhds_iff.1 hv
  refine ⟨D.qmk '' u', D.qmk '' v', D.isOpenMap_qmk _ hu'o, D.isOpenMap_qmk _ hv'o,
    ⟨x, hxu', rfl⟩, ⟨y, hyv', rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact huv (Set.mk_mem_prod (hu'u ha) (hv'v hb)) ((D.qmk_eq_iff a b).1 hab.symm)

instance secondCountable : SecondCountableTopology D.P :=
  Topology.IsOpenQuotientMap.secondCountableTopology (π := D.qmk)
    ⟨D.qmk_surjective, D.isLocalHomeomorph_mk.continuous, D.isLocalHomeomorph_mk.isOpenMap⟩

/-- The bundle projection. -/
noncomputable def proj : D.P → HcircOpens :=
  Quotient.lift (fun z : D.Q => (⟨toE6.symm (D.base z), D.base_mem_U6 z.2⟩ : HcircOpens))
    (fun a b h => Subtype.ext (congrArg toE6.symm h.1))

/-- The circle action: vertical translation by `t`. -/
noncomputable def rot (t : ℝ) : D.P → D.P :=
  Quotient.map (fun z : D.Q => (⟨z + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩ : D.Q))
    (fun _ _ h => D.rel_add_ev t h)

theorem rot_mk (t : ℝ) (z : D.Q) :
    D.rot t (D.qmk z) = D.qmk ⟨z + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩ := rfl

theorem proj_mk (z : D.Q) : D.proj (D.qmk z) = ⟨toE6.symm (D.base z), D.base_mem_U6 z.2⟩ := rfl

/-- **Lemma (smoothness of `proj`).** `proj ∘ mk = (z ↦ toE6.symm (base z))` is smooth (affine on each piece,
`contMDiff_toE6_symm`, `Opens` charts), and `mk` is a surjective local diffeomorphism (compose with local inverses:
`IsLocalDiffeomorphAt` gives a `PartialDiffeomorph` around each point). -/
theorem proj_smooth : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ D.proj := by
  intro p
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  refine ((D.isLocalDiffeomorph_mk z).contMDiffAt_comp_iff (m := ∞) le_rfl).1 ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp z.2
  have hW : ∀ᶠ a : D.Q in 𝓝 z, (a : E7) ∈ D.W i :=
    (continuous_subtypeVal.continuousAt.eventually ((D.isOpen_W i).mem_nhds hi))
  have hb : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (fun a : D.Q => D.base a) z := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hW.mono fun a ha => D.base_eq_baseL ha)
    exact ((D.baseL_contDiff i).contMDiff.contMDiffAt).comp z (contMDiff_subtypeVal.contMDiffAt)
  have hsm : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (fun a : D.Q => toE6.symm (D.base a)) z :=
    (contMDiff_toE6_symm.contMDiffAt).comp z hb
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (Subtype.val : HcircOpens → H)
      ((D.proj ∘ D.qmk) z) := TauCeti.isLocalDiffeomorph_subtype_val _
  refine ContMDiffWithinAt.of_comp_isLocalDiffeomorph (s := Set.univ) hloc ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    exact hsm.continuousAt.continuousWithinAt
  · rw [contMDiffWithinAt_univ]
    exact hsm

/-- **Lemma (joint smoothness of the action).** `(t, mk z) ↦ mk (z + t ev)`; `Prod.map id mk` is a surjective local
diffeomorphism of `ℝ × Q` onto `ℝ × P`, and the composite is `mk ∘ (translation)`, smooth. -/
theorem rot_smooth_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) 𝓘(ℝ, E7) ∞ fun q : ℝ × D.P => D.rot q.1 q.2 := by
  rintro ⟨t, p⟩
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  have hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) ∞
      (Prod.map id D.qmk) (t, z) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
      (D.isLocalDiffeomorph_mk z)
  refine (hloc.contMDiffAt_comp_iff (m := ∞) le_rfl).1 ?_
  let T : ℝ × D.Q → D.Q := fun q => ⟨(q.2 : E7) + q.1 • engineA_ev, (D.Qset_add_ev q.2 q.1).2 q.2.2⟩
  have hTv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) 𝓘(ℝ, E7) ∞ fun q : ℝ × D.Q => ((T q : D.Q) : E7) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) 𝓘(ℝ, E7) ∞ fun q : ℝ × D.Q => (q.2 : E7) :=
      contMDiff_subtypeVal.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × D.Q => q.1 := contMDiff_fst
    exact h1.add (h2.smul contMDiff_const)
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E7)) 𝓘(ℝ, E7) ∞ T := by
    have hloc' : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Subtype.val : D.Q → E7) :=
      TauCeti.isLocalDiffeomorph_subtype_val
    refine ContMDiff.of_comp_isLocalDiffeomorph hloc' ?_ hTv
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact hTv.continuous
  have := D.contMDiff_mk.comp hT (x := (t, z))
  exact this

theorem rot_smooth (t : ℝ) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (D.rot t) :=
  D.rot_smooth_joint.comp (contMDiff_const.prodMk contMDiff_id)

theorem rot_zero (p : D.P) : D.rot 0 p = p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  rw [rot_mk]; congr 1; apply Subtype.ext; simp

theorem rot_add (s t : ℝ) (p : D.P) : D.rot (s + t) p = D.rot s (D.rot t p) := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  rw [rot_mk, rot_mk, rot_mk]; congr 1; apply Subtype.ext
  simp only [add_smul]; abel

theorem rot_int (n : ℤ) (p : D.P) : D.rot (2 * Real.pi * n) p = p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  rw [rot_mk]
  apply Eq.symm
  rw [D.qmk_eq_iff]
  exact D.rel_add_two_pi (z : E7) n

theorem rot_two_pi (p : D.P) : D.rot (2 * Real.pi) p = p := by
  simpa using D.rot_int 1 p

theorem rot_free (t : ℝ) (p : D.P) (h : D.rot t p = p) : ∃ n : ℤ, t = 2 * Real.pi * n := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  rw [rot_mk, D.qmk_eq_iff] at h
  obtain ⟨n, hn⟩ := D.rel_same_piece h (D.idx_add_ev z t)
  refine ⟨-n, ?_⟩
  simp only [D.fib_add_ev] at hn
  push_cast; linarith

theorem proj_rot (t : ℝ) (p : D.P) : D.proj (D.rot t p) = D.proj p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  rw [rot_mk, proj_mk, proj_mk]
  exact Subtype.ext (congrArg toE6.symm (D.base_add_ev z t))

/-- The point of `Q` over `y ∈ B_i` in piece `i` with phase `0`. -/
noncomputable def sec (i : ℕ) (y : E6) : E7 := engineA_e67 (y + D.τ i, 0)

theorem fstL_sec (i : ℕ) (y : E6) : engineA_fstL (D.sec i y) = y + D.τ i := by
  simp [sec, engineA_fstL]

theorem sec_mem {i : ℕ} {y : E6} (hy : y ∈ Metric.ball (D.b i) (D.r i)) : D.sec i y ∈ D.W i := by
  show engineA_fstL (D.sec i y) - D.τ i ∈ Metric.ball (D.b i) (D.r i)
  rw [fstL_sec]; simpa using hy

theorem base_sec {i : ℕ} {y : E6} (hy : y ∈ Metric.ball (D.b i) (D.r i)) : D.base (D.sec i y) = y := by
  rw [base, D.idx_eq (D.sec_mem hy), fstL_sec]; abel

theorem proj_surjective : Function.Surjective D.proj := by
  intro y
  have hy : toE6 y.1 ∈ engineA_U6 := by
    show toE6.symm (toE6 y.1) ∈ Hcirc
    rw [Equiv.symm_apply_apply]; exact y.2
  obtain ⟨i, hi⟩ := D.hcover _ hy
  refine ⟨D.qmk ⟨D.sec i (toE6 y.1), Set.mem_iUnion.2 ⟨i, D.sec_mem hi⟩⟩, ?_⟩
  rw [proj_mk]; apply Subtype.ext
  show toE6.symm (D.base (D.sec i (toE6 y.1))) = y.1
  rw [D.base_sec hi]; exact toE6.symm_apply_apply _

theorem fibre_orbit (p q : D.P) (h : D.proj p = D.proj q) : ∃ t, q = D.rot t p := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  obtain ⟨w, rfl⟩ := D.qmk_surjective q
  rw [proj_mk, proj_mk] at h
  have hb : D.base z = D.base w := toE6.symm.injective (congrArg Subtype.val h)
  obtain ⟨S, hS, hbd⟩ := D.exists_filling (D.base_mem z.2) (hb ▸ D.base_mem w.2)
  refine ⟨D.fib w - D.fib z + plInt D.F S / D.gs, ?_⟩
  rw [rot_mk]
  apply Eq.symm
  rw [D.qmk_eq_iff]
  refine ⟨?_, S, hS, ?_, 0, ?_⟩
  · rw [base_add_ev, hb]
  · rw [idx_add_ev, base_add_ev]; exact hbd
  · rw [fib_add_ev]; push_cast; ring

/-- The section map `y ↦ sec i y` is smooth. -/
theorem contDiff_sec (i : ℕ) : ContDiff ℝ ∞ (D.sec i) := by
  unfold sec
  exact engineA_e67.contDiff.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)

/-- **Lemma (local sections).** On `B_i`, `y ↦ mk (sec i (toE6 y))` is a smooth section (smooth into `Q`, then
`contMDiff_mk`); every point of `H°` lies in some `B_i` (`hcover`). -/
theorem local_section (y : HcircOpens) : ∃ U ∈ 𝓝 y, ∃ s : HcircOpens → D.P,
    ContMDiffOn 𝓘(ℝ, E6) 𝓘(ℝ, E7) ∞ s U ∧ ∀ x ∈ U, D.proj (s x) = x := by
  classical
  have hy : toE6 y.1 ∈ engineA_U6 := by
    show toE6.symm (toE6 y.1) ∈ Hcirc
    rw [Equiv.symm_apply_apply]; exact y.2
  obtain ⟨i, hi⟩ := D.hcover _ hy
  have hmem : ∀ x : HcircOpens, toE6 x.1 ∈ Metric.ball (D.b i) (D.r i) →
      D.sec i (toE6 x.1) ∈ D.Qset := fun x hx => Set.mem_iUnion.2 ⟨i, D.sec_mem hx⟩
  let g0 : D.Q := ⟨D.sec i (toE6 y.1), hmem y hi⟩
  let g : HcircOpens → D.Q := fun x =>
    if hx : toE6 x.1 ∈ Metric.ball (D.b i) (D.r i) then ⟨D.sec i (toE6 x.1), hmem x hx⟩ else g0
  have hT : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ (fun x : HcircOpens => toE6 x.1) :=
    contMDiff_toE6.comp contMDiff_subtypeVal
  have hU : IsOpen {x : HcircOpens | toE6 x.1 ∈ Metric.ball (D.b i) (D.r i)} :=
    Metric.isOpen_ball.preimage hT.continuous
  have hval : ∀ x ∈ {x : HcircOpens | toE6 x.1 ∈ Metric.ball (D.b i) (D.r i)},
      (g x : E7) = D.sec i (toE6 x.1) := by
    intro x hx
    have hx' : toE6 x.1 ∈ Metric.ball (D.b i) (D.r i) := hx
    simp only [g, dif_pos hx']
  have hsecm : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, E7) ∞ (fun x : HcircOpens => D.sec i (toE6 x.1)) :=
    (D.contDiff_sec i).contMDiff.comp hT
  have hgc : ContinuousOn g {x : HcircOpens | toE6 x.1 ∈ Metric.ball (D.b i) (D.r i)} := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hsecm.continuous.continuousOn.congr hval
  have hgm : ContMDiffOn 𝓘(ℝ, E6) 𝓘(ℝ, E7) ∞ g {x : HcircOpens | toE6 x.1 ∈ Metric.ball (D.b i) (D.r i)} := by
    have hloc : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (Subtype.val : D.Q → E7) :=
      TauCeti.isLocalDiffeomorph_subtype_val
    refine ContMDiffOn.of_comp_isLocalDiffeomorph hloc hgc ?_
    exact hsecm.contMDiffOn.congr hval
  refine ⟨_, hU.mem_nhds hi, fun x => D.qmk (g x), D.contMDiff_mk.comp_contMDiffOn hgm, ?_⟩
  intro x hx
  rw [proj_mk]
  apply Subtype.ext
  show toE6.symm (D.base (g x)) = x.1
  have : D.base (g x) = toE6 x.1 := by
    have := D.base_sec (y := toE6 x.1) hx
    rw [← this]
    congr 1
    exact hval x hx
  rw [this]; exact toE6.symm_apply_apply _

/-- The connection form on `Q` (smooth form with flat values `θ0`). -/
noncomputable def θQ : TauCeti.SmoothForm 𝓘(ℝ, E7) D.Q ℝ 1 :=
  ⟨fun z => D.θ0 z,
    ((TauCeti.isSmoothForm_opens_iff (fun _ => rfl)).mpr D.θ0_contDiffOn).mem_smoothBundleForms⟩

/-- **Lemma (descent of `θ_Q`).** `θ_Q` is basic for `mk` (`RoughForm.isBasic_iff`: if `mk x = mk x'`, the
deck map `φ` of `deck_flat` satisfies `dmk_{x'} ∘ dφ_x = dmk_x` and `θ0 x' (dφ_x v) = θ0 x v`), hence `θ_Q = mk^*θ`
for a rough `θ` (`RoughForm.exists_mpullback_eq_iff_isBasic`, derivatives of `mk` invertible:
`IsLocalDiffeomorph.isInvertible_mfderiv`), smooth by `IsLocalDiffeomorph.isSmoothForm_mpullback_iff`. -/
theorem exists_θ : ∃ θ : TauCeti.SmoothForm 𝓘(ℝ, E7) D.P ℝ 1,
    TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk θ = D.θQ := by
  have hbasic : TauCeti.RoughForm.IsBasic 𝓘(ℝ, E7) D.qmk D.θQ.val := by
    refine EngineAFormAuxTheta.isBasic_of_flat_deck D.Q D.qmk D.isLocalDiffeomorph_mk D.θQ.val
      D.θ0 (fun _ => rfl) ?_
    intro x y hxy
    obtain ⟨φ, hφ, hφx, hev, hθ⟩ := D.deck_flat x.2 y.2 ((D.qmk_eq_iff x y).1 hxy)
    refine ⟨φ, hφ, hφx, ?_, hθ⟩
    filter_upwards [hev] with w ⟨hw, hφw, hr⟩
    exact ⟨hw, hφw, (D.qmk_eq_iff ⟨w, hw⟩ ⟨φ w, hφw⟩).2 hr⟩
  have hinv : ∀ x, (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk x).HasRightInverse := fun x =>
    .of_isInvertible (D.isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) x)
  obtain ⟨β, hβ⟩ := (TauCeti.RoughForm.exists_mpullback_eq_iff_isBasic hinv).2 hbasic
  have hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ β :=
    (D.isLocalDiffeomorph_mk.isSmoothForm_mpullback_iff D.qmk_surjective (by simp)).1
      (hβ ▸ D.θQ.isSmoothForm)
  exact ⟨⟨β, TauCeti.IsSmoothForm.mem_smoothBundleForms hsm⟩, Subtype.ext hβ⟩

/-- The connection form on `P`. -/
noncomputable def θ : TauCeti.SmoothForm 𝓘(ℝ, E7) D.P ℝ 1 := D.exists_θ.choose

/-- **Lemma (`θ(∂_t rot) = g_s`).** `t ↦ rot t (mk z) = mk (z + t ev)`, chain rule (`mfderiv_comp`), `θ_Q = mk^*θ`,
`θ0_ev`. -/
theorem θ_generator (p : D.P) :
    D.θ.val p ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t ↦ D.rot t p) 0 (1 : ℝ)] = D.gs := by
  obtain ⟨z, rfl⟩ := D.qmk_surjective p
  have hfun : (fun t : ℝ => D.rot t (D.qmk z)) = D.qmk ∘ D.curveQ z := rfl
  have hqm : ∀ z', D.curveQ z 0 = z' →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t ↦ D.rot t (D.qmk z)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk z' (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.curveQ z) 0 (1 : ℝ)) := by
    rintro z' rfl
    rw [hfun, mfderiv_comp 0 ((D.contMDiff_mk _).mdifferentiableAt (by simp))
      ((D.contMDiff_curveQ z _).mdifferentiableAt (by simp))]
    rfl
  rw [hqm z (D.curveQ_zero z)]
  have hθ : TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk D.θ = D.θQ :=
    D.exists_θ.choose_spec
  have h2 := TauCeti.SmoothForm.mpullback_apply_one D.qmk D.contMDiff_mk D.θ z
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.curveQ z) 0 (1 : ℝ))
  have h3 := congrArg (fun form : TauCeti.SmoothForm 𝓘(ℝ, E7) D.Q ℝ 1 =>
    form.val z ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.curveQ z) 0 (1 : ℝ)]) hθ
  refine h2.symm.trans (h3.trans ?_)
  have hv : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.curveQ z) 0 (1 : ℝ) : E7)) = engineA_ev :=
    D.mfderiv_curveQ z
  show D.θ0 z ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.curveQ z) 0 (1 : ℝ)] = D.gs
  rw [hv]
  exact D.θ0_ev z

/-- **Lemma (`rot_t^*θ = θ`).** Injectivity of `mk^*` (`IsLocalDiffeomorph.mpullback_injective`), `rot_t ∘ mk = mk ∘ T_t`
(`T_t` the translation of `Q`), `mpullback_comp`, and `T_t^*θ_Q = θ_Q` (`θ0_add_ev`, derivative of a translation is
the identity). -/
theorem θ_rot (t : ℝ) : TauCeti.SmoothForm.mpullback (D.rot t) (D.rot_smooth t) D.θ = D.θ := by
  have hsurj : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk x) := fun x =>
    (D.isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) x).surjective
  apply TauCeti.SmoothForm.mpullback_injective_of_surjective D.contMDiff_mk D.qmk_surjective hsurj
  have hθ : TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk D.θ = D.θQ :=
    D.exists_θ.choose_spec
  have hcomm : D.rot t ∘ D.qmk = D.qmk ∘ D.transQ t := funext fun z => D.rot_mk t z
  have key : TauCeti.SmoothForm.mpullback (D.transQ t) (D.contMDiff_transQ t) D.θQ = D.θQ := by
    apply Subtype.ext
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    rw [TauCeti.SmoothForm.mpullback_apply]
    have hv : (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.transQ t) z (v i)) = v :=
      funext fun i => D.mfderiv_transQ t z (v i)
    show D.θ0 (z + t • engineA_ev) (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.transQ t) z (v i)) = D.θ0 z v
    rw [hv, D.θ0_add_ev]
  show TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk
      (TauCeti.SmoothForm.mpullback (D.rot t) (D.rot_smooth t) D.θ) =
    TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk D.θ
  rw [TauCeti.SmoothForm.mpullback_mpullback_of_comp_eq D.contMDiff_mk (D.rot_smooth t)
    (D.contMDiff_transQ t) D.contMDiff_mk hcomm, hθ, key]

/-- **Lemma (curvature `dθ = proj^*F'`).** Pull back along `mk` (injective):
`mk^* dθ = d(mk^*θ) = dθ_Q` (`TauCeti.mextDerivₗ_mpullback`), flat value `extDeriv θ0` (`mextDeriv_opens_eq_extDeriv`)
`= ω(base) ∘ fstL` (`extDeriv_θ0`); `mk^* proj^* F' = (proj ∘ mk)^* F'` (`mpullback_comp`) with the same flat value
(derivative of `z ↦ toE6.symm (base z)` is `fstL` in the charts, `engineA_flat` definition). -/
theorem dθ : TauCeti.mextDerivₗ 𝓘(ℝ, E7) 1 D.θ =
    TauCeti.SmoothForm.mpullback D.proj D.proj_smooth D.F := by
  have hsurj : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) D.qmk x) := fun x =>
    (D.isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) x).surjective
  apply TauCeti.SmoothForm.mpullback_injective_of_surjective D.contMDiff_mk D.qmk_surjective hsurj
  have hθ : TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk D.θ = D.θQ :=
    D.exists_θ.choose_spec
  show TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk (TauCeti.mextDerivₗ 𝓘(ℝ, E7) 1 D.θ) =
    TauCeti.SmoothForm.mpullback D.qmk D.contMDiff_mk
      (TauCeti.SmoothForm.mpullback D.proj D.proj_smooth D.F)
  rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback D.qmk D.contMDiff_mk 1 D.θ, hθ,
    TauCeti.SmoothForm.mpullback_mpullback]
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TauCeti.SmoothForm.mpullback_apply]
  have hL : ∀ w : Fin 2 → E7, (TauCeti.mextDerivₗ 𝓘(ℝ, E7) 1 D.θQ).val z w =
      (engineA_flat D.F (D.base z)).compContinuousLinearMap engineA_fstL w := by
    intro w
    show TauCeti.mextDeriv D.θQ.val z w = _
    rw [TauCeti.mextDeriv_opens_eq_extDeriv (ω₀ := D.θ0) (show ∀ x : D.Q, D.θQ.val x = D.θ0 x from fun _ => rfl),
      D.extDeriv_θ0 z.2]
    rfl
  refine (hL v).trans ?_
  have hg : (D.proj ∘ D.qmk) = D.projQ := rfl
  rw [hg]
  have hv : (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.projQ z (v i)) = fun i => engineA_fstL (v i) :=
    funext fun i => D.mfderiv_projQ z (v i)
  rw [hv]
  have hF : D.F.val (D.projQ z) = engineA_flat D.F (D.base z) := by
    have hm : toE6.symm (D.base z) ∈ Hcirc := D.base_mem_U6 z.2
    simp only [engineA_flat, hm, ↓reduceDIte]
    rfl
  rw [hF]
  rfl

/-- The `TrivDatum` built from the data. -/
noncomputable def datum : EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens D.F Unit 1 1 D.gs 𝓘(ℝ, E7) where
  P := D.P
  proj := D.proj
  proj_smooth := D.proj_smooth
  proj_surjective := D.proj_surjective
  rot := D.rot
  rot_smooth_joint := D.rot_smooth_joint
  rot_smooth := D.rot_smooth
  rot_zero := D.rot_zero
  rot_add := D.rot_add
  rot_two_pi := D.rot_two_pi
  rot_free := D.rot_free
  proj_rot := D.proj_rot
  fibre_orbit := D.fibre_orbit
  local_section := D.local_section
  θ := D.θ
  θ_generator := D.θ_generator
  θ_rot := D.θ_rot
  dθ := D.dθ
  lift := fun _ p => p
  lift_smooth := fun _ => contMDiff_id
  lift_one := fun _ => rfl
  lift_mul := fun _ _ _ => rfl
  proj_lift := fun _ _ => rfl
  lift_rot := fun _ t p => by simp
  lift_θ := fun _ => by
    have := TauCeti.SmoothForm.mpullback_id (I := 𝓘(ℝ, E7)) (M := D.P) (F := ℝ) (k := 1)
    show TauCeti.SmoothForm.mpullback id contMDiff_id D.θ = _
    rw [this]; simp

end EngineAData

/-- **Lemma A, `prequantisation_exists`** (exact statement, conclusion with `TrivDatum` unfolded), from the cover
`engineA_exists_cover` and the construction of this file. -/
theorem prequantisation_exists' {gs : ℝ} (hgs : 0 < gs) (F' : Form2)
    (hclosed : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0)
    (hint : ∀ S : Chain2, S.IsClosed → S.InHcirc → ∃ n : ℤ, plInt F' S = 2 * Real.pi * gs * n) :
    Nonempty (EqPrequantumDatum 𝓘(ℝ, E6) HcircOpens F' Unit 1 1 gs 𝓘(ℝ, E7)) := by
  obtain ⟨b, r, ho, hr, hball, hseg, hcover⟩ := engineA_exists_cover
  exact ⟨EngineAData.datum ⟨gs, F', hgs, hclosed, hint, ptO, b, r, ho, hr, hball, hseg, hcover⟩⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
