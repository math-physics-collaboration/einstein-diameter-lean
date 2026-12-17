import EinsteinSmallDiameter.Assembly.Potentials
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Helpers for `Approx/Forms.lean`

* `FormsAuxGreen`: a Green function of the unit lattice `ℤ²` with the properties of `exists_green_unit`
  is invariant under the coordinate reflections `x ↦ (−x₀, x₁)`, `x ↦ (x₀, −x₁)` and under lattice
  translations (Liouville's theorem for the bounded periodic harmonic function `G ∘ R − G`).
* `FormsAuxArr`: `arrayPot` is invariant under sign changes of the horizontal coordinates and under
  `z ↦ ±z + 2k`.
-/

open EinsteinSmallDiameter.Assembly.Potentials InnerProductSpace Laplacian Metric Filter Topology
open scoped ContDiff

namespace EinsteinSmallDiameter.Approx

namespace FormsAuxGreen


noncomputable def flipE (i : Fin 2) : E2 ≃ₗᵢ[ℝ] E2 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin 2 => if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem flipE_apply (i j : Fin 2) (x : E2) : flipE i x j = if j = i then -x j else x j := by
  unfold flipE
  by_cases h : j = i <;> simp [h]

theorem flipE_flipE (i : Fin 2) (x : E2) : flipE i (flipE i x) = x := by
  ext j
  rw [flipE_apply, flipE_apply]
  by_cases h : j = i <;> simp [h]

/-- The properties of the unit-lattice Green function used here. -/
structure GProps (G g : E2 → ℝ) : Prop where
  per0 : ∀ x, G (x + EuclideanSpace.single 0 1) = G x
  per1 : ∀ x, G (x + EuclideanSpace.single 1 1) = G x
  smooth : ContDiffOn ℝ ∞ G (rectLattice 1 1)ᶜ
  lap : ∀ x ∉ rectLattice 1 1, Laplacian.laplacian G x = -2 * Real.pi
  gsm : ContDiffOn ℝ ∞ g (ball 0 (1 / 2))
  expand : ∀ x ∈ ball (0 : E2) (1 / 2), x ≠ 0 → G x = Real.log ‖x‖ + g x

/-- lattice vector -/
noncomputable def lv (m n : ℤ) : E2 :=
  (m : ℝ) • EuclideanSpace.single 0 1 + (n : ℝ) • EuclideanSpace.single 1 1

theorem lv_mem (m n : ℤ) : lv m n ∈ rectLattice 1 1 := ⟨m, n, by simp [lv], by simp [lv]⟩

theorem mem_lat_iff (x : E2) : x ∈ rectLattice 1 1 ↔ ∃ m n : ℤ, x = lv m n := by
  constructor
  · rintro ⟨m, n, h0, h1⟩
    refine ⟨m, n, ?_⟩
    ext j; fin_cases j <;> simp [lv, h0, h1]
  · rintro ⟨m, n, rfl⟩; exact lv_mem m n

theorem lv_add (m n m' n' : ℤ) : lv m n + lv m' n' = lv (m + m') (n + n') := by
  ext j; fin_cases j <;> simp [lv]

theorem GProps.per_int0 {G g : E2 → ℝ} (h : GProps G g) (x : E2) (m : ℤ) :
    G (x + (m : ℝ) • EuclideanSpace.single 0 1) = G x := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    have : x + ((i + 1 : ℤ) : ℝ) • EuclideanSpace.single 0 1 =
        (x + (i : ℝ) • EuclideanSpace.single 0 1) + EuclideanSpace.single 0 1 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [this, h.per0]; simpa using ih x
  | pred i ih =>
    have := h.per0 (x + ((-(i : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single 0 1)
    have e : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 0 1 =
        x + ((-(i : ℤ) : ℤ) : ℝ) • EuclideanSpace.single 0 1 := by
      push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    rw [e, ih] at this
    exact this.symm

theorem GProps.per_int1 {G g : E2 → ℝ} (h : GProps G g) (x : E2) (m : ℤ) :
    G (x + (m : ℝ) • EuclideanSpace.single 1 1) = G x := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    have : x + ((i + 1 : ℤ) : ℝ) • EuclideanSpace.single 1 1 =
        (x + (i : ℝ) • EuclideanSpace.single 1 1) + EuclideanSpace.single 1 1 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [this, h.per1]; simpa using ih x
  | pred i ih =>
    have := h.per1 (x + ((-(i : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single 1 1)
    have e : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single 1 1 + EuclideanSpace.single 1 1 =
        x + ((-(i : ℤ) : ℤ) : ℝ) • EuclideanSpace.single 1 1 := by
      push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    rw [e, ih] at this
    exact this.symm

theorem GProps.per_lat {G g : E2 → ℝ} (h : GProps G g) (x l : E2) (hl : l ∈ rectLattice 1 1) :
    G (x + l) = G x := by
  obtain ⟨m, n, rfl⟩ := (mem_lat_iff l).1 hl
  unfold lv
  rw [← add_assoc, h.per_int1, h.per_int0]

theorem flip_mem_lat (i : Fin 2) {l : E2} (hl : l ∈ rectLattice 1 1) : flipE i l ∈ rectLattice 1 1 := by
  obtain ⟨m, n, h0, h1⟩ := hl
  refine ⟨if i = 0 then -m else m, if i = 1 then -n else n, ?_, ?_⟩
  · rw [flipE_apply]; fin_cases i <;> simp [h0]
  · rw [flipE_apply]; fin_cases i <;> simp [h1]

theorem flip_mem_lat_iff (i : Fin 2) {x : E2} : flipE i x ∈ rectLattice 1 1 ↔ x ∈ rectLattice 1 1 :=
  ⟨fun h => by simpa [flipE_flipE] using flip_mem_lat i h, flip_mem_lat i⟩

theorem isClosed_lat : IsClosed (rectLattice 1 1 : Set E2) := by
  have h : (rectLattice 1 1 : Set E2) =
      (fun x : E2 => x 0) ⁻¹' Set.range ((↑) : ℤ → ℝ) ∩ (fun x : E2 => x 1) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [rectLattice, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨m, n, h0, h1⟩; exact ⟨⟨m, by simp [h0]⟩, ⟨n, by simp [h1]⟩⟩
    · rintro ⟨⟨m, h0⟩, ⟨n, h1⟩⟩; exact ⟨m, n, by simp [← h0], by simp [← h1]⟩
  rw [h]
  have hc : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  exact (hc.preimage (by fun_prop)).inter (hc.preimage (by fun_prop))


theorem lap_continuousAt {u : E2 → ℝ} {x : E2} (hu : ContDiffAt ℝ 2 u x) : ContinuousAt (Δ u) x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  have hc := hu.continuousAt_iteratedFDeriv (k := 2) (by norm_num)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ
    ![(stdOrthonormalBasis ℝ E2) i, (stdOrthonormalBasis ℝ E2) i]).continuous.continuousAt.comp hc

theorem lat_ball_unique {l y : E2} (hl : l ∈ rectLattice 1 1) (hy : y ∈ rectLattice 1 1)
    (hb : y ∈ ball l (1 / 2)) : y = l := by
  obtain ⟨m, n, h0, h1⟩ := hl
  obtain ⟨m', n', h0', h1'⟩ := hy
  have hd : dist y l < 1 / 2 := hb
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at hd
  have hs : (y 0 - l 0) ^ 2 + (y 1 - l 1) ^ 2 < 1 / 4 := by
    have := (Real.sqrt_lt' (by norm_num)).1 hd
    simp only [Real.dist_eq, sq_abs] at this
    linarith
  rw [h0, h0', h1, h1'] at hs
  have a0 : (m' : ℝ) - m = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ ((m' : ℝ) - m) ^ 2 := by
      have : ((m' - m : ℤ) : ℝ) ≠ 0 := by push_cast; exact hne
      have h1 : (1 : ℤ) ≤ (m' - m) ^ 2 := by
        have : m' - m ≠ 0 := fun h => this (by simp [h])
        nlinarith [sq_pos_of_ne_zero this]
      exact_mod_cast h1
    nlinarith [sq_nonneg (((n' : ℝ)) * 1 - n * 1)]
  have a1 : (n' : ℝ) - n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ ((n' : ℝ) - n) ^ 2 := by
      have : ((n' - n : ℤ) : ℝ) ≠ 0 := by push_cast; exact hne
      have h1 : (1 : ℤ) ≤ (n' - n) ^ 2 := by
        have : n' - n ≠ 0 := fun h => this (by simp [h])
        nlinarith [sq_pos_of_ne_zero this]
      exact_mod_cast h1
    nlinarith [sq_nonneg (((m' : ℝ)) * 1 - m * 1)]
  have e0 : (m' : ℝ) = m := by linarith
  have e1 : (n' : ℝ) = n := by linarith
  ext j; fin_cases j
  · simp [h0, h0', e0]
  · simp [h1, h1', e1]


theorem GProps.flip_eq {G g : E2 → ℝ} (h : GProps G g) (i : Fin 2) (x : E2) :
    G (flipE i x) = G x := by
  set R := flipE i with hR
  set w : E2 → ℝ := fun x => G (R x) - G x with hw
  have hopen : IsOpen (rectLattice 1 1 : Set E2)ᶜ := isClosed_lat.isOpen_compl
  have wper : ∀ x l, l ∈ rectLattice 1 1 → w (x + l) = w x := by
    intro x l hl
    simp only [hw, map_add]
    rw [h.per_lat _ _ (flip_mem_lat i hl), h.per_lat _ _ hl]
  have wsym : ∀ x, w (R x) = - w x := by
    intro x; simp [hw, hR, flipE_flipE]
  have Rcd : ContDiff ℝ 2 R := R.toContinuousLinearEquiv.contDiff
  -- off the lattice
  have hoff : ∀ y, y ∉ rectLattice 1 1 → ContDiffAt ℝ 2 w y ∧ Δ w y = 0 := by
    intro y hy
    have hGy : ContDiffAt ℝ 2 G y :=
      ((h.smooth.contDiffAt (hopen.mem_nhds hy)).of_le (by simp))
    have hRy : R y ∉ rectLattice 1 1 := fun hh => hy ((flip_mem_lat_iff i).1 hh)
    have hGRy : ContDiffAt ℝ 2 G (R y) :=
      ((h.smooth.contDiffAt (hopen.mem_nhds hRy)).of_le (by simp))
    have hc : ContDiffAt ℝ 2 (G ∘ R) y := hGRy.comp y Rcd.contDiffAt
    refine ⟨hc.sub hGy, ?_⟩
    have e : w = (G ∘ R) - G := rfl
    rw [e, hc.laplacian_sub hGy, TauCeti.laplacian_comp_linearIsometryEquiv_right R G,
      Function.comp_apply, h.lap _ hRy, h.lap _ hy, sub_self]
  have hgat : ∀ z ∈ ball (0 : E2) (1 / 2), ContDiffAt ℝ 2 g z := fun z hz =>
    (h.gsm.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
  -- at lattice points
  have hlatpt : ∀ l ∈ rectLattice 1 1, HarmonicAt w l := by
    intro l hl
    set u : E2 → ℝ := fun y => g (R (y - l)) - g (y - l) with hu
    have hRl : R l ∈ rectLattice 1 1 := flip_mem_lat i hl
    have hmem : ∀ y ∈ ball l (1 / 2), y - l ∈ ball (0 : E2) (1 / 2) := by
      intro y hy
      simpa [mem_ball_zero_iff, dist_eq_norm] using hy
    have hmemR : ∀ y ∈ ball l (1 / 2), R (y - l) ∈ ball (0 : E2) (1 / 2) := by
      intro y hy
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.1 (hmem y hy)
    have hwu : ∀ y ∈ ball l (1 / 2), w y = u y := by
      intro y hy
      by_cases hyl : y = l
      · subst hyl
        have h1 := h.per_lat 0 (R y) hRl
        have h2 := h.per_lat 0 y hl
        simp only [zero_add] at h1 h2
        simp [hw, hu, h1, h2]
      · have hne : y - l ≠ 0 := sub_ne_zero.2 hyl
        have hne' : R (y - l) ≠ 0 := fun hh => hne (R.map_eq_zero_iff.1 hh)
        have e1 : G y = Real.log ‖y - l‖ + g (y - l) := by
          have := h.per_lat (y - l) l hl
          rw [sub_add_cancel] at this
          rw [this]; exact h.expand _ (hmem y hy) hne
        have e2 : G (R y) = Real.log ‖R (y - l)‖ + g (R (y - l)) := by
          have := h.per_lat (R (y - l)) (R l) hRl
          rw [← map_add, sub_add_cancel] at this
          rw [this]; exact h.expand _ (hmemR y hy) hne'
        show G (R y) - G y = g (R (y - l)) - g (y - l)
        rw [e1, e2, LinearIsometryEquiv.norm_map]; ring
    have hucd : ∀ y ∈ ball l (1 / 2), ContDiffAt ℝ 2 u y := by
      intro y hy
      have c1 : ContDiffAt ℝ 2 (fun y => y - l) y := (contDiff_id.sub contDiff_const).contDiffAt
      have c2 : ContDiffAt ℝ 2 (fun y => R (y - l)) y := Rcd.contDiffAt.comp y c1
      exact (ContDiffAt.comp y (hgat _ (hmemR y hy)) c2 : ContDiffAt ℝ 2 (fun y => g (R (y - l))) y).sub
        (ContDiffAt.comp y (hgat _ (hmem y hy)) c1 : ContDiffAt ℝ 2 (fun y => g (y - l)) y)
    have hball : ball l (1 / 2) ∈ 𝓝 l := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
    have hev : ∀ y ∈ ball l (1 / 2), w =ᶠ[𝓝 y] u := fun y hy =>
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hwu
    have hlt : ∀ y ∈ ball l (1 / 2), y ∈ rectLattice 1 1 → y = l := fun y hy hyl =>
      lat_ball_unique hl hyl hy
    have hlapu : ∀ y ∈ ball l (1 / 2), y ≠ l → Δ u y = 0 := by
      intro y hy hyl
      rw [← (laplacian_congr_nhds (hev y hy)).eq_of_nhds]
      exact (hoff y (fun hh => hyl (hlt y hy hh))).2
    have hlapl : Δ u l = 0 := by
      have hc := lap_continuousAt (hucd l (mem_ball_self (by norm_num)))
      have h1 : Tendsto (Δ u) (𝓝[≠] l) (𝓝 (Δ u l)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun _ : E2 => (0 : ℝ)) (𝓝[≠] l) (𝓝 0) := tendsto_const_nhds
      refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hy hyl
      exact hlapu y hy hyl
    refine ⟨(hucd l (mem_ball_self (by norm_num))).congr_of_eventuallyEq (hev l (mem_ball_self (by norm_num))), ?_⟩
    filter_upwards [hball] with y hy
    by_cases hyl : y = l
    · subst hyl
      rw [(laplacian_congr_nhds (hev y hy)).eq_of_nhds]; exact hlapl
    · rw [(laplacian_congr_nhds (hev y hy)).eq_of_nhds]; exact hlapu y hy hyl
  have harm : HarmonicOnNhd w Set.univ := by
    intro x _
    by_cases hx : x ∈ rectLattice 1 1
    · exact hlatpt x hx
    · exact ⟨(hoff x hx).1, Filter.eventually_of_mem (hopen.mem_nhds hx) (fun y hy => (hoff y hy).2)⟩
  have hcont : Continuous w := continuousOn_univ.1 harm.continuousOn
  set K : Set E2 := {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_Icc.preimage (by fun_prop : Continuous fun x : E2 => x 0)).inter
        (isClosed_Icc.preimage (by fun_prop : Continuous fun x : E2 => x 1))
    · refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := 2)).subset ?_
      rintro x ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
  have hrange : Set.range w ⊆ w '' K := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x + lv (-⌊x 0⌋) (-⌊x 1⌋), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, wper x _ (lv_mem _ _)⟩
    · simp only [lv]; simp; linarith [Int.floor_le (x 0)]
    · simp only [lv]; simp; linarith [Int.lt_floor_add_one (x 0)]
    · simp only [lv]; simp; linarith [Int.floor_le (x 1)]
    · simp only [lv]; simp; linarith [Int.lt_floor_add_one (x 1)]
  have hbd : Bornology.IsBounded (Set.range w) := (hKc.image hcont).isBounded.subset hrange
  obtain ⟨c, hc⟩ := harm.exists_const_forall_eq_of_bounded hbd
  have h0 : c = 0 := by
    have h1 := hc (R x)
    rw [wsym, hc x] at h1
    linarith
  have := hc x
  rw [h0] at this
  simp only [hw] at this
  linarith



end FormsAuxGreen

namespace FormsAuxArr


theorem norm_shift (Y : E3) (c : ℝ) :
    ‖Y - c • ez‖ = Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2 + (Y 2 - c) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [ez, Real.norm_eq_abs, sq_abs]

theorem norm_zero' (Y : E3) : ‖Y‖ = Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) := by
  have := norm_shift Y 0
  simpa using this

theorem arrayPot_symm (Y Y' : E3) (h0 : Y 0 ^ 2 = Y' 0 ^ 2) (h1 : Y 1 ^ 2 = Y' 1 ^ 2)
    (h2 : Y 2 = Y' 2 ∨ Y 2 = - Y' 2) : arrayPot Y = arrayPot Y' := by
  have n0 : ‖Y‖ = ‖Y'‖ := by
    rw [norm_zero', norm_zero', h0, h1]
    rcases h2 with h | h <;> simp [h]
  unfold arrayPot
  rw [n0]
  congr 2
  refine tsum_congr (fun j => ?_)
  rcases h2 with h | h
  · have a : ‖Y - (2 * ((j:ℝ) + 1)) • ez‖ = ‖Y' - (2 * ((j:ℝ) + 1)) • ez‖ := by
      rw [norm_shift, norm_shift, h0, h1, h]
    have b : ‖Y + (2 * ((j:ℝ) + 1)) • ez‖ = ‖Y' + (2 * ((j:ℝ) + 1)) • ez‖ := by
      have := fun (Z : E3) => norm_shift Z (-(2 * ((j:ℝ) + 1)))
      simp only [neg_smul, sub_neg_eq_add] at this
      rw [this, this, h0, h1, h]
    rw [a, b]
  · have a : ‖Y - (2 * ((j:ℝ) + 1)) • ez‖ = ‖Y' + (2 * ((j:ℝ) + 1)) • ez‖ := by
      have := fun (Z : E3) => norm_shift Z (-(2 * ((j:ℝ) + 1)))
      simp only [neg_smul, sub_neg_eq_add] at this
      rw [this, norm_shift, h0, h1, h]
      congr 1; ring
    have b : ‖Y + (2 * ((j:ℝ) + 1)) • ez‖ = ‖Y' - (2 * ((j:ℝ) + 1)) • ez‖ := by
      have := fun (Z : E3) => norm_shift Z (-(2 * ((j:ℝ) + 1)))
      simp only [neg_smul, sub_neg_eq_add] at this
      rw [this, norm_shift, h0, h1, h]
      congr 1; ring
    rw [a, b]; ring

theorem arrayPot_shift_int (Y : E3) (k : ℤ) :
    arrayPot (Y + ((2 * k : ℝ)) • ez) = arrayPot Y := by
  induction k using Int.induction_on generalizing Y with
  | zero => simp
  | succ i ih =>
    have : Y + ((2 * ((i + 1 : ℤ) : ℝ) : ℝ)) • ez = (Y + (2 * (i : ℝ)) • ez) + (2 : ℝ) • ez := by
      push_cast
      rw [add_assoc, ← add_smul]; congr 2; ring
    rw [this, (arrayPot_props).2.2]; simpa using ih Y
  | pred i ih =>
    have h := (arrayPot_props).2.2 (Y + ((2 * ((-(i : ℤ) - 1 : ℤ) : ℝ) : ℝ)) • ez)
    have e : Y + ((2 * ((-(i : ℤ) - 1 : ℤ) : ℝ) : ℝ)) • ez + (2 : ℝ) • ez =
        Y + ((2 * ((-(i : ℤ) : ℤ) : ℝ) : ℝ)) • ez := by
      push_cast
      rw [add_assoc, ← add_smul]; congr 2; ring
    rw [e, ih] at h
    exact h.symm



end FormsAuxArr

end EinsteinSmallDiameter.Approx
