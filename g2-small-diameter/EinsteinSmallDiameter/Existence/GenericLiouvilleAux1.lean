import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Aux for the Liouville theorem: geometry of a locally finite union of codimension-`≥ 2` subspaces

Auxiliary file for `GenericLiouville.lean`. Statements: `L` is closed and null; the `s`-neighbourhood
of `L` meets every ball in measure `≤ M s²` (uniformly in the centre); `∫_{ball} d^δ ≤ B` for
`-1 < δ < 0`, uniformly in the centre.
-/

open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter.Existence

abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem volume_box_euclid {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    volume {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)} =
      ∏ i, ENNReal.ofReal (2 * a i) := by
  have h := PiLp.volume_preserving_ofLp ι
  have hset : {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)} =
      (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) ⁻¹' (Set.pi univ fun i => Ioo (-a i) (a i)) := by
    ext y; simp
  rw [hset, h.measure_preimage (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.volume_Ioo]; congr 1; ring


theorem volume_slab_le {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (Eu n)) (hcard : Fintype.card ι = n) (i0 i1 : ι) (h01 : i0 ≠ i1)
    (p : Eu n) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    volume {x : Eu n | ‖x - p‖ < R ∧ |⟪b i0, x - p⟫| < r ∧ |⟪b i1, x - p⟫| < r} ≤
      ENNReal.ofReal ((2 * r) ^ 2 * (2 * R) ^ (n - 2)) := by
  set a : ι → ℝ := fun i => if i = i0 ∨ i = i1 then r else R with ha
  have hsub : {x : Eu n | ‖x - p‖ < R ∧ |⟪b i0, x - p⟫| < r ∧ |⟪b i1, x - p⟫| < r} ⊆
      (fun x => b.repr (x - p)) ⁻¹' {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)} := by
    rintro x ⟨h1, h2, h3⟩ i
    simp only [mem_preimage, mem_setOf_eq, OrthonormalBasis.repr_apply_apply]
    have hgen : |⟪b i, x - p⟫| ≤ ‖x - p‖ := by
      have := abs_real_inner_le_norm (b i) (x - p)
      simpa using this
    by_cases hi : i = i0 ∨ i = i1
    · simp only [ha, if_pos hi]
      rcases hi with rfl | rfl
      · exact abs_lt.1 h2
      · exact abs_lt.1 h3
    · simp only [ha, if_neg hi]
      exact abs_lt.1 (hgen.trans_lt h1)
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)} := by
    have : {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)} =
      (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) ⁻¹' (Set.pi univ fun i => Ioo (-a i) (a i)) := by
      ext y; simp
    rw [this]
    exact (MeasurableSet.univ_pi fun i => measurableSet_Ioo).preimage
      (PiLp.volume_preserving_ofLp ι).measurable
  refine (measure_mono hsub).trans ?_
  have e1 : volume ((fun x => b.repr (x - p)) ⁻¹' {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)})
      = volume {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)} := by
    have : (fun x => b.repr (x - p)) ⁻¹' {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)}
        = (fun x => x + (-p)) ⁻¹' (b.repr ⁻¹' {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Ioo (-a i) (a i)}) := by
      ext x; simp [sub_eq_add_neg]
    rw [this, measure_preimage_add_right, b.measurePreserving_repr.measure_preimage hmeas.nullMeasurableSet]
  rw [e1, volume_box_euclid]
  -- the product
  have hprod : ∏ i, ENNReal.ofReal (2 * a i) =
      ENNReal.ofReal (2 * r) ^ 2 * ENNReal.ofReal (2 * R) ^ (n - 2) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i0)]
    rw [← Finset.prod_erase_mul _ _ (show i1 ∈ Finset.univ.erase i0 by simp [h01.symm])]
    have hc : ∏ x ∈ (Finset.univ.erase i0).erase i1, ENNReal.ofReal (2 * a x)
        = ∏ x ∈ (Finset.univ.erase i0).erase i1, ENNReal.ofReal (2 * R) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [ha, if_neg (show ¬ (x = i0 ∨ x = i1) by tauto)]
    rw [hc, Finset.prod_const, Finset.card_erase_of_mem (by simp [h01.symm]),
      Finset.card_erase_of_mem (by simp), Finset.card_univ, hcard]
    simp only [ha, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    have : n - 1 - 1 = n - 2 := by omega
    rw [this]; ring
  rw [hprod, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]


theorem volume_tube_le {n : ℕ} (S : AffineSubspace ℝ (Eu n))
    (hc : Module.finrank ℝ S.direction + 2 ≤ n) {p : Eu n} (hp : p ∈ S) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    volume {x : Eu n | ‖x - p‖ < R ∧ ∃ y ∈ S, dist x y < r} ≤
      ENNReal.ofReal ((2 * r) ^ 2 * (2 * R) ^ (n - 2)) := by
  classical
  set D := S.direction with hD
  have hdim : Module.finrank ℝ D + Module.finrank ℝ Dᗮ = n := by
    have := Submodule.finrank_add_finrank_orthogonal D
    simpa using this
  have h2 : 2 ≤ Module.finrank ℝ Dᗮ := by omega
  let ob := stdOrthonormalBasis ℝ Dᗮ
  let v : Fin 2 → Eu n := fun j => (ob (Fin.castLE h2 j) : Eu n)
  have hv : Orthonormal ℝ v := by
    have h1 : Orthonormal ℝ (fun j : Fin 2 => ob (Fin.castLE h2 j)) :=
      ob.orthonormal.comp _ (Fin.castLE_injective h2)
    exact h1.comp_linearIsometry Dᗮ.subtypeₗᵢ
  have hvinj : Function.Injective v := hv.linearIndependent.injective
  have hv' : Orthonormal ℝ ((↑) : Set.range v → Eu n) := by
    rwa [orthonormal_subtype_range hvinj]
  obtain ⟨u, b, hsub, hb⟩ := hv'.exists_orthonormalBasis_extension
  have hmem : ∀ j, v j ∈ u := fun j => hsub ⟨j, rfl⟩
  let i0 : u := ⟨v 0, hmem 0⟩
  let i1 : u := ⟨v 1, hmem 1⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Subtype.val h
    exact absurd (hvinj this) (by decide)
  have hcard : Fintype.card u = n := by
    have := Module.finrank_eq_card_basis b.toBasis
    simpa using this.symm
  have hb0 : b i0 ∈ Dᗮ := by
    have : b i0 = v 0 := by simpa using congrFun hb i0
    rw [this]; exact (ob (Fin.castLE h2 0)).2
  have hb1 : b i1 ∈ Dᗮ := by
    have : b i1 = v 1 := by simpa using congrFun hb i1
    rw [this]; exact (ob (Fin.castLE h2 1)).2
  refine le_trans (measure_mono ?_) (volume_slab_le b hcard i0 i1 h01 p hR hr)
  rintro x ⟨hx, y, hy, hxy⟩
  have key : ∀ e ∈ Dᗮ, ‖e‖ = 1 → |⟪e, x - p⟫| < r := by
    intro e he hen
    have h0 : ⟪e, y - p⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (AffineSubspace.vsub_mem_direction hy hp) he
    have : x - p = (x - y) + (y - p) := by abel
    rw [this, inner_add_right, h0, add_zero]
    calc |⟪e, x - y⟫| ≤ ‖e‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ = dist x y := by rw [hen, one_mul, dist_eq_norm]
      _ < r := hxy
  exact ⟨hx, key _ hb0 (b.orthonormal.1 i0), key _ hb1 (b.orthonormal.1 i1)⟩


noncomputable abbrev Lset {n : ℕ} (𝓕 : Set (AffineSubspace ℝ (Eu n))) : Set (Eu n) :=
  ⋃ S ∈ 𝓕, (S : Set (Eu n))

theorem volume_tube_global {n : ℕ} (𝓕 : Set (AffineSubspace ℝ (Eu n)))
    (hcodim : ∀ S ∈ 𝓕, Module.finrank ℝ S.direction + 2 ≤ n) (N₀ : ℕ)
    (hfin : ∀ x : Eu n, {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x0 : Eu n) (s : ℝ), 0 < s → s ≤ 1 →
      volume (ball x0 R ∩ {x | ∃ y ∈ Lset 𝓕, dist x y < s}) ≤ ENNReal.ofReal (M * s ^ 2) := by
  classical
  obtain ⟨t, htsub, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Eu n) (R + 1)) one_pos
  set tf := ht.toFinset with htf
  refine ⟨(tf.card * N₀ : ℕ) * 4 * (2 * (2 * R + 2)) ^ (n - 2), by positivity, ?_⟩
  intro x0 s hs hs1
  -- the finite family of subspaces
  let F : Eu n → Finset (AffineSubspace ℝ (Eu n)) := fun c => (hfin (x0 + c)).1.toFinset
  let G : Finset (AffineSubspace ℝ (Eu n)) := tf.biUnion F
  have hGcard : G.card ≤ tf.card * N₀ := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ c ∈ tf, (F c).card ≤ ∑ c ∈ tf, N₀ := by
          refine Finset.sum_le_sum fun c _ => ?_
          have := (hfin (x0 + c)).2
          rwa [Set.ncard_eq_toFinset_card _ (hfin (x0 + c)).1] at this
      _ = tf.card * N₀ := by simp
  have hGmem : ∀ S ∈ G, S ∈ 𝓕 ∧ ∃ p ∈ S, dist p x0 ≤ R + 2 := by
    intro S hS
    obtain ⟨c, hc, hSc⟩ := Finset.mem_biUnion.1 hS
    have hSc' := (hfin (x0 + c)).1.mem_toFinset.1 hSc
    obtain ⟨p, hpS, hpb⟩ := hSc'.2
    have hcR : ‖c‖ ≤ R + 1 := by
      have := htsub (ht.mem_toFinset.1 hc)
      simpa using this
    refine ⟨hSc'.1, p, hpS, ?_⟩
    have h1 : dist p (x0 + c) < 1 := hpb
    calc dist p x0 ≤ dist p (x0 + c) + dist (x0 + c) x0 := dist_triangle _ _ _
      _ ≤ 1 + ‖c‖ := by
          rw [dist_eq_norm (x0 + c) x0]; simp only [add_sub_cancel_left]; linarith
      _ ≤ R + 2 := by linarith
  have hsub : ball x0 R ∩ {x | ∃ y ∈ Lset 𝓕, dist x y < s} ⊆
      ⋃ S ∈ G, (ball x0 R ∩ {x | ∃ y ∈ (S : Set (Eu n)), dist x y < s}) := by
    rintro x ⟨hx, y, hyL, hxy⟩
    simp only [Lset, mem_iUnion] at hyL
    obtain ⟨S, hS𝓕, hyS⟩ := hyL
    have hyb : y - x0 ∈ closedBall (0 : Eu n) (R + 1) := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      have : dist x x0 < R := hx
      calc dist y x0 ≤ dist y x + dist x x0 := dist_triangle _ _ _
        _ ≤ R + 1 := by rw [dist_comm y x]; linarith
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov hyb)
    have hcG : S ∈ G := by
      refine Finset.mem_biUnion.2 ⟨c, ht.mem_toFinset.2 hc, ?_⟩
      refine (hfin (x0 + c)).1.mem_toFinset.2 ⟨hS𝓕, y, hyS, ?_⟩
      have : dist (y - x0) c < 1 := hyc
      rw [mem_ball, dist_eq_norm]
      rw [dist_eq_norm] at this
      convert this using 2; abel
    exact mem_biUnion hcG ⟨hx, y, hyS, hxy⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le G _).trans ?_)
  calc ∑ S ∈ G, volume (ball x0 R ∩ {x | ∃ y ∈ (S : Set (Eu n)), dist x y < s})
      ≤ ∑ S ∈ G, ENNReal.ofReal ((2 * s) ^ 2 * (2 * (2 * R + 2)) ^ (n - 2)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        obtain ⟨hS𝓕, p, hpS, hp⟩ := hGmem S hS
        refine le_trans (measure_mono ?_)
          (volume_tube_le S (hcodim S hS𝓕) hpS (R := 2 * R + 2) (by linarith) hs)
        rintro x ⟨hx, hy⟩
        refine ⟨?_, hy⟩
        rw [← dist_eq_norm]
        have : dist x x0 < R := hx
        calc dist x p ≤ dist x x0 + dist x0 p := dist_triangle _ _ _
          _ < 2 * R + 2 := by rw [dist_comm x0 p]; linarith
    _ = G.card * ENNReal.ofReal ((2 * s) ^ 2 * (2 * (2 * R + 2)) ^ (n - 2)) := by simp
    _ ≤ ENNReal.ofReal ((tf.card * N₀ : ℕ) * 4 * (2 * (2 * R + 2)) ^ (n - 2) * s ^ 2) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hG : (G.card : ℝ) ≤ ((tf.card * N₀ : ℕ) : ℝ) := by exact_mod_cast hGcard
        have hp : 0 ≤ (2 * s) ^ 2 * (2 * (2 * R + 2)) ^ (n - 2) := by positivity
        calc (G.card : ℝ) * ((2 * s) ^ 2 * (2 * (2 * R + 2)) ^ (n - 2))
            ≤ ((tf.card * N₀ : ℕ) : ℝ) * ((2 * s) ^ 2 * (2 * (2 * R + 2)) ^ (n - 2)) :=
              mul_le_mul_of_nonneg_right hG hp
          _ = _ := by ring


theorem lintegral_dist_rpow_le {n : ℕ} (𝓕 : Set (AffineSubspace ℝ (Eu n)))
    (hne : (Lset 𝓕).Nonempty)
    (hcodim : ∀ S ∈ 𝓕, Module.finrank ℝ S.direction + 2 ≤ n) (N₀ : ℕ)
    (hfin : ∀ x : Eu n, {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀)
    {R δ : ℝ} (hR : 0 < R) (hδ : -1 < δ) (hδ0 : δ < 0) :
    ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ x0 : Eu n,
      ∫⁻ x in ball x0 R, ENNReal.ofReal (infDist x (Lset 𝓕) ^ δ) ≤ B := by
  obtain ⟨M, hM0, hM⟩ := volume_tube_global 𝓕 hcodim N₀ hfin hR
  have hp : 2 / δ < -1 := by
    rw [div_lt_iff_of_neg hδ0]; linarith
  refine ⟨volume (ball (0 : Eu n) R) + ENNReal.ofReal (M * |δ| / (2 + δ)),
    ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, ENNReal.ofReal_ne_top⟩, fun x0 => ?_⟩
  have hmeas : Measurable fun x : Eu n => infDist x (Lset 𝓕) ^ δ :=
    (continuous_infDist_pt _).measurable.pow_const δ
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict (ball x0 R))
    (Eventually.of_forall fun x => Real.rpow_nonneg infDist_nonneg _) hmeas.aemeasurable]
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Ioc (0:ℝ) 1, (volume.restrict (ball x0 R)) {a | t < infDist a (Lset 𝓕) ^ δ}
      ≤ volume (ball (0 : Eu n) R) := by
    calc _ ≤ ∫⁻ t in Ioc (0:ℝ) 1, volume (ball (0 : Eu n) R) := by
          refine lintegral_mono fun t => ?_
          refine (measure_mono (subset_univ _)).trans ?_
          rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
      _ = volume (ball (0 : Eu n) R) := by simp
  have hint : IntegrableOn (fun t : ℝ => M * t ^ (2/δ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hp one_pos).const_mul M
  have h2 : ∫⁻ t in Ioi (1:ℝ), (volume.restrict (ball x0 R)) {a | t < infDist a (Lset 𝓕) ^ δ}
      ≤ ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (M * t ^ (2/δ)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht1 : (1:ℝ) < t := ht
    have t0 : 0 < t := by linarith
    set s := t ^ (1/δ) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos t0 _
    have hs1 : s ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos ht1.le
      exact (div_neg_of_pos_of_neg one_pos hδ0).le
    have hss : s ^ 2 = t ^ (2/δ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num; ring_nf
    rw [Measure.restrict_apply' measurableSet_ball]
    refine le_trans (measure_mono ?_) ((hM x0 s hs0 hs1).trans (by rw [hss]))
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx2, ?_⟩
    have hx1' : t < infDist x (Lset 𝓕) ^ δ := hx1
    have hxd : 0 < infDist x (Lset 𝓕) := by
      rcases (infDist_nonneg : 0 ≤ infDist x (Lset 𝓕)).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow hδ0.ne] at hx1'; linarith
      · exact h
    have : infDist x (Lset 𝓕) < s := by
      have := Real.rpow_lt_rpow_of_neg t0 hx1' (show 1/δ < 0 from
        div_neg_of_pos_of_neg one_pos hδ0)
      rw [← Real.rpow_mul hxd.le, mul_one_div_cancel hδ0.ne, Real.rpow_one] at this
      exact this
    exact (infDist_lt_iff hne).1 this
  have h3 : ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (M * t ^ (2/δ))
      = ENNReal.ofReal (M * |δ| / (2 + δ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg hM0 (Real.rpow_nonneg (by have : (1:ℝ) < t := ht; linarith) _))]
    congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hp one_pos, Real.one_rpow,
      abs_of_neg hδ0]
    have hd0 : δ ≠ 0 := hδ0.ne
    have : 2 / δ + 1 = (2 + δ) / δ := by field_simp
    rw [this]
    have h2d : (2 + δ) ≠ 0 := by linarith
    field_simp
  exact add_le_add h1 (h2.trans h3.le)


theorem isClosed_Lset {n : ℕ} (𝓕 : Set (AffineSubspace ℝ (Eu n)))
    (hfin : ∀ x : Eu n, {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite) :
    IsClosed (Lset 𝓕) := by
  have : Lset 𝓕 = ⋃ S : 𝓕, ((S : AffineSubspace ℝ (Eu n)) : Set (Eu n)) := by
    ext; simp [Lset]
  rw [this]
  refine LocallyFinite.isClosed_iUnion ?_ ?_
  · intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    have h := (hfin x).preimage (f := ((↑) : 𝓕 → AffineSubspace ℝ (Eu n)))
      (Subtype.val_injective.injOn)
    refine h.subset ?_
    intro S hS
    exact ⟨S.2, hS⟩
  · intro S
    exact AffineSubspace.isClosed_of_finiteDimensional _

theorem volume_Lset_eq_zero {n : ℕ} (𝓕 : Set (AffineSubspace ℝ (Eu n)))
    (hcodim : ∀ S ∈ 𝓕, Module.finrank ℝ S.direction + 2 ≤ n) (N₀ : ℕ)
    (hfin : ∀ x : Eu n, {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀) :
    volume (Lset 𝓕) = 0 := by
  have h : ∀ k : ℕ, volume (Lset 𝓕 ∩ ball (0 : Eu n) (k + 1)) = 0 := by
    intro k
    obtain ⟨M, hM0, hM⟩ := volume_tube_global 𝓕 hcodim N₀ hfin (R := k + 1) (by positivity)
    refine le_antisymm ?_ bot_le
    have hle : ∀ m : ℕ, volume (Lset 𝓕 ∩ ball (0 : Eu n) (k + 1)) ≤
        ENNReal.ofReal (M * (1 / (m + 1 : ℝ)) ^ 2) := by
      intro m
      refine le_trans (measure_mono ?_) (hM 0 (1 / (m + 1 : ℝ)) (by positivity) ?_)
      · rintro x ⟨hxL, hxb⟩
        exact ⟨hxb, x, hxL, by simpa using (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))⟩
      · rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (M * (1 / (m + 1 : ℝ)) ^ 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have : Tendsto (fun m : ℕ => M * (1 / (m + 1 : ℝ)) ^ 2) atTop (nhds (M * 0 ^ 2)) :=
        (h0.pow 2).const_mul M
      simpa using ENNReal.tendsto_ofReal this
    exact ge_of_tendsto' ht hle
  have hU : Lset 𝓕 ⊆ ⋃ k : ℕ, (Lset 𝓕 ∩ ball (0 : Eu n) (k + 1)) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.2 ⟨k, hx, ?_⟩
    rw [mem_ball, dist_zero_right]; linarith
  exact measure_mono_null hU (measure_iUnion_null h)

end EinsteinSmallDiameter.Existence
