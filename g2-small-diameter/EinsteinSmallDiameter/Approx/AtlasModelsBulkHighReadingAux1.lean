import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasBulkAux5
open scoped ContDiff Manifold
open Bundle Manifold Filter Metric Set
/-!
# Reading lemmas, geometry

L1: link between the model's deleted set `mdlLall` (`bplane`/`cylPlane`) and `rmin`, lift of the chart centre, base coordinates.
L2: flow domain from the base curve alone (`mdl_flowDomain`, a copy of `abx_flowDomain` with the margin hypothesis replaced).
Main statements: `mdl_rmin_ge_infDist`, `mdl_lift_exists`, `mdl_proj_centre`, `mdl_flowDomain`, `mdl_flowDomain_model`, `mdl_chart_rmin`.
-/

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil Models
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem mdl_symm_y5 (z : E6) : (toE6.symm z).y5 = z 4 := rfl

theorem mdl_cf_coord (P : Params) (w u : E6) (t : ℝ) (j : Fin 4) :
    coordL P (bIdx j) * hY (toE6.symm (abxCFt P w u t)) (bIdx j) =
      coordL P (bIdx j) * hY (toE6.symm u) (bIdx j) + t * w ⟨j.1 + 1, by omega⟩ := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  fin_cases j <;> simp [abxCFt, coordL, hY, bIdx, abx_symm_y2, abx_symm_y3, abx_symm_y4, mdl_symm_y5] <;> field_simp

theorem mdl_base_coord (P : Params) (s : ℝ) (u : E6) (v : E7) (t : ℝ) (j : Fin 4) :
    coordL P (bIdx j) * hY (toE6.symm (abxCFt P (s • v16 v) u t)) (bIdx j) =
      coordL P (bIdx j) * hY (toE6.symm u) (bIdx j) + t * (s * E7.coord (bIdx j) v) := by
  rw [mdl_cf_coord]
  congr 2
  fin_cases j <;> simp [v16, bIdx] <;> rfl

theorem mdl_cyl_near (v : E7) {i j : Fin 7} (hij : i ≠ j) (a b : ℝ) :
    ∃ w ∈ (cylPlane i j a b : Set E7),
      dist v w ≤ Real.sqrt ((E7.coord i v - a) ^ 2 + (E7.coord j v - b) ^ 2) := by
  set w : E7 := v + (a - E7.coord i v) • E7.e i + (b - E7.coord j v) • E7.e j with hw
  have hmem : w ∈ (cylPlane i j a b : Set E7) := by
    show E7.coord i w = a ∧ E7.coord j w = b
    simp [hw, E7.coord_e, hij, hij.symm]
  refine ⟨w, hmem, ?_⟩
  have hx : w - v = (a - E7.coord i v) • E7.e i + (b - E7.coord j v) • E7.e j := by simp only [hw]; abel
  have hsum : ‖w - v‖ ^ 2 = (E7.coord i v - a) ^ 2 + (E7.coord j v - b) ^ 2 := by
    rw [E7.norm_sq_eq, Fintype.sum_eq_add i j hij]
    · simp [hx, E7.coord_e, hij, hij.symm]; ring
    · rintro k ⟨hki, hkj⟩; simp [hx, E7.coord_e, hki, hkj]
  rw [dist_comm, dist_eq_norm]
  calc ‖w - v‖ = Real.sqrt (‖w - v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_of_eq hsum)

theorem mdl_dist_bound (P : Params) (y₀ y : H) {s : ℝ} (hs : 0 < s) (v : E7)
    (hv : ∀ i : Fin 7, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) → coordL P i * (hY y i - hY y₀ i) = s * E7.coord i v)
    {i j : Fin 7} (hij : i ≠ j) (hi : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5)
    (a b : ℝ) (Lset : Set E7)
    (hsub : (cylPlane i j ((coordL P i * a - coordL P i * hY y₀ i) / s)
      ((coordL P j * b - coordL P j * hY y₀ j) / s) : Set E7) ⊆ Lset) :
    s * infDist v Lset ≤ Real.sqrt ((coordL P i * (hY y i - a)) ^ 2 + (coordL P j * (hY y j - b)) ^ 2) := by
  obtain ⟨w, hw, hd⟩ := mdl_cyl_near v hij ((coordL P i * a - coordL P i * hY y₀ i) / s)
    ((coordL P j * b - coordL P j * hY y₀ j) / s)
  have h1 : infDist v Lset ≤ dist v w := Metric.infDist_le_dist_of_mem (hsub hw)
  have e1 : s * (E7.coord i v - (coordL P i * a - coordL P i * hY y₀ i) / s) = coordL P i * (hY y i - a) := by
    have := hv i hi
    field_simp
    linarith
  have e2 : s * (E7.coord j v - (coordL P j * b - coordL P j * hY y₀ j) / s) = coordL P j * (hY y j - b) := by
    have := hv j hj
    field_simp
    linarith
  set A : ℝ := (E7.coord i v - (coordL P i * a - coordL P i * hY y₀ i) / s) ^ 2 +
    (E7.coord j v - (coordL P j * b - coordL P j * hY y₀ j) / s) ^ 2 with hA
  have hs2 : s * Real.sqrt A = Real.sqrt (s ^ 2 * A) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hA2 : s ^ 2 * A = (coordL P i * (hY y i - a)) ^ 2 + (coordL P j * (hY y j - b)) ^ 2 := by
    rw [← e1, ← e2, hA]; ring
  calc s * infDist v Lset ≤ s * Real.sqrt A := mul_le_mul_of_nonneg_left (h1.trans hd) hs.le
    _ = _ := by rw [hs2, hA2]

theorem mdl_Phi3_symm (y : H) : (Phi Fam.F3)⁻¹ y = Phi3inv y := by
  calc (Phi Fam.F3)⁻¹ y = (Phi Fam.F3)⁻¹ (Phi Fam.F3 (Phi3inv y)) := by
        show _ = (Phi3)⁻¹ (Phi3 (Phi3inv y)); rw [Phi3_inv]; rfl
    _ = Phi3inv y := by simp

theorem mdl_Phi1_symm (y : H) : (Phi Fam.F1)⁻¹ y = Phi1inv y := by
  calc (Phi Fam.F1)⁻¹ y = (Phi Fam.F1)⁻¹ (Phi Fam.F1 (Phi1inv y)) := by
        show _ = (Phi1)⁻¹ (Phi1 (Phi1inv y)); rw [Phi1_inv]; rfl
    _ = Phi1inv y := by simp

theorem mdl_Phi2_symm (y : H) : (Phi Fam.F2)⁻¹ y = Phi2inv y := by
  calc (Phi Fam.F2)⁻¹ y = (Phi Fam.F2)⁻¹ (Phi Fam.F2 (Phi2inv y)) := by
        show _ = (Phi2)⁻¹ (Phi2 (Phi2inv y)); rw [Phi2_inv]; rfl
    _ = Phi2inv y := by simp

theorem mdl_rmin_ge_infDist (P : Params) (y₀ y : H) {s : ℝ} (hs : 0 < s) (v : E7)
    (hv : ∀ j : Fin 4, coordL P (bIdx j) * (hY y (bIdx j) - hY y₀ (bIdx j)) = s * E7.coord (bIdx j) v) :
    s * infDist v (⋃ Q ∈ mdlLall P y₀ s, (Q : Set E7)) ≤ rmin P.L2 P.L3 P.LT y := by
  have hv' : ∀ i : Fin 7, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) →
      coordL P i * (hY y i - hY y₀ i) = s * E7.coord i v := by
    intro i hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [hv 0, hv 1, hv 2, hv 3]
  have hmem : ∀ (f : Fin 4) (m n : ℤ), (bplane P y₀ s f m n : Set E7) ⊆ ⋃ Q ∈ mdlLall P y₀ s, (Q : Set E7) :=
    fun f m n => Set.subset_biUnion_of_mem (u := fun Q : AffineSubspace ℝ E7 => (Q : Set E7))
      (show bplane P y₀ s f m n ∈ mdlLall P y₀ s from ⟨(f, m, n), rfl⟩)
  unfold rmin
  refine le_ciInf fun p => ?_
  obtain ⟨F, a, b, c, hpar⟩ := p
  obtain ⟨ha, hb, hc⟩ := hpar
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 2 * m := ⟨a / 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, b = 2 * n := ⟨b / 2, by omega⟩
  have hmR : (a : ℝ) = 2 * m := by exact_mod_cast hm
  have hnR : (b : ℝ) = 2 * n := by exact_mod_cast hn
  rw [rPlane, Xpl_fst, Xpl_snd, Xpl_thd]
  have hfin : ∀ X Y Z : ℝ, Real.sqrt (X ^ 2 + Y ^ 2) ≤ Real.sqrt (X ^ 2 + Y ^ 2 + Z ^ 2) :=
    fun X Y Z => Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Z])
  cases F
  · have h := mdl_dist_bound P y₀ y hs v hv' (i := 4) (j := 5) (by decide) (by decide) (by decide) (2 * m) (2 * n) _
      (by simpa [bplane, famIJ, famOff] using hmem 0 m n)
    refine h.trans ((le_of_eq ?_).trans (hfin _ _ _))
    congr 1
    simp [coordL, hY, Phi, hmR, hnR] <;> ring
  · have h := mdl_dist_bound P y₀ y hs v hv' (i := 2) (j := 3) (by decide) (by decide) (by decide)
      (2 * (m : ℝ) + 1) (2 * (n : ℝ) + 1) _
      (by simpa [bplane, famIJ, famOff] using hmem 1 m n)
    refine h.trans ((le_of_eq ?_).trans (hfin _ _ _))
    congr 1
    simp [coordL, hY, mdl_Phi3_symm, Phi3inv, hmR, hnR] <;> ring
  · have h := mdl_dist_bound P y₀ y hs v hv' (i := 2) (j := 5) (by decide) (by decide) (by decide)
      (2 * (m : ℝ)) (2 * (-(n : ℝ)) + 1) _
      (by simpa [bplane, famIJ, famOff] using hmem 2 m (-n))
    refine h.trans ((le_of_eq ?_).trans (hfin _ _ _))
    congr 1
    simp [coordL, hY, mdl_Phi1_symm, Phi1inv, hmR, hnR] <;> ring
  · have h := mdl_dist_bound P y₀ y hs v hv' (i := 3) (j := 4) (by decide) (by decide) (by decide)
      (2 * (n : ℝ)) (2 * (m : ℝ) + 1) _
      (by simpa [bplane, famIJ, famOff] using hmem 3 n m)
    refine h.trans ((le_of_eq ?_).trans (hfin _ _ _))
    congr 1
    simp [coordL, hY, mdl_Phi2_symm, Phi2inv, hmR, hnR] <;> ring


theorem mdl_flowDomain (I : ConstructionInput) (w : E6) (p : BulkCover I.D) {c : ℝ} (hcR : I.P.R < c)
    (hbase : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ rmin I.P.L2 I.P.L3 I.P.LT
      (toE6.symm (abxCFt I.P w (toE6 (bulkProj I.D p)) t))) :
    ((1 : ℝ), p) ∈ TauCeti.flowDomain (hVec I w) := by
  have hv1 := abx_hVec_smooth1 I w
  have hw := norm_nonneg w
  set Jt : Set ℝ := {t | (t, p) ∈ TauCeti.flowDomain (hVec I w)} with hJt
  have hJo : IsOpen Jt :=
    (TauCeti.isOpen_flowDomain hv1).preimage (continuous_id.prodMk continuous_const)
  have hJc : Jt.OrdConnected := TauCeti.ordConnected_setOf_mem_flowDomain (hVec I w) p
  have h0 : (0 : ℝ) ∈ Jt := TauCeti.mem_flowDomain_zero hv1 p
  by_contra h1
  have hlt : ∀ t ∈ Jt, t < 1 := fun t ht => by
    by_contra hge
    push_neg at hge
    exact h1 (hJc.out h0 ht ⟨zero_le_one, hge⟩)
  have hne : Jt.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove Jt := ⟨1, fun t ht => (hlt t ht).le⟩
  set b := sSup Jt with hbdef
  have hb : IsLUB Jt b := isLUB_csSup hne hbdd
  have hb0 : 0 < b := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo 0 h0
    have : ε / 2 ∈ Jt := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    exact lt_of_lt_of_le (half_pos hε) (hb.1 this)
  set γ : ℝ → BulkCover I.D := fun s => TauCeti.flowOf (hVec I w) s p with hγdef
  have hγ : IsMIntegralCurveOn (I := 𝓘₇) γ (hVec I w) Jt := TauCeti.isMIntegralCurveOn_flowOf hv1 p
  set u : ℝ → E6 := fun s => toE6 (bulkProj I.D (γ s)) with hudef
  have hd : ∀ t ∈ Jt, HasDerivAt u (abxF I.P w (u t)) t := by
    intro t ht
    have := abx_u_hasDerivAt I w hJo hγ ht
    simpa [abxF, hudef] using this
  have hu0 : u 0 = toE6 (bulkProj I.D p) := by simp [hudef, hγdef]
  set ρ : ℝ := (‖toE6 (bulkProj I.D p)‖ + 1) *
    Real.exp (12 * ‖w‖ * (I.P.LT⁻¹ + I.P.L2⁻¹ + I.P.L3⁻¹) + 1) with hρ
  have hK := abx_compact I hcR ρ
  have hprior : ∀ t ∈ Jt, 0 ≤ t → TauCeti.flowOf (hVec I w) t p ∈
      {q : BulkCover I.D | c ≤ rTot I.D q ∧ ‖toE6 (bulkProj I.D q)‖ ≤ ρ} := by
    intro t ht ht0
    have hsub : Icc (0 : ℝ) t ⊆ Jt := hJc.out h0 ht
    constructor
    · have h1t := hlt t ht
      show c ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (TauCeti.flowOf (hVec I w) t p))
      have hb := hbase t ⟨ht0, h1t.le⟩
      have hcf := abx_flow_base_cf I w p ht
      rw [← hcf, Equiv.symm_apply_apply] at hb
      exact hb
    · have := abx_gronwall I.P w u t ht0 (hlt t ht).le (fun s hs => hd s (hsub hs)) t ⟨ht0, le_rfl⟩
      rw [hu0] at this
      exact this
  have hesc := TauCeti.eventually_flowOf_notMem hv1 hb hK
  obtain ⟨t, ht1, ht2⟩ := (hesc.and (Ioo_mem_nhdsLT hb0)).exists
  obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup hne ht2.2
  have htJ : t ∈ Jt := hJc.out h0 ht' ⟨ht2.1.le, htt'.le⟩
  exact ht1 (hprior t htJ ht2.1.le)



theorem mdl_lift_exists (I : ConstructionInput) (y : H) (hy : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT y) :
    ∃ c : BulkCover I.D, bulkProj I.D c = y := by
  have hpos : 0 < rmin I.P.L2 I.P.L3 I.P.LT y := lt_trans I.P.R_pos hy
  have hyc : y ∈ Hcirc := by
    intro hyp
    rw [planeSet_eq_iUnion] at hyp
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hyp
    have h0 := (rPlane_eq_zero_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos p y).2 hp
    have h1 := rmin_le_rPlane I.P.L2 I.P.L3 I.P.LT p y
    linarith
  obtain ⟨x, hx⟩ := I.D.proj_surjective (⟨y, hyc⟩ : HcircOpens)
  refine ⟨⟨x, ?_⟩, ?_⟩
  · show I.P.R < rTot I.D x
    unfold rTot
    rw [hx]; exact hy
  · show ((I.D.proj x : HcircOpens) : H) = y
    rw [hx]

theorem mdl_proj_centre (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (v : E7)
    (hex : ∃ c : BulkCover I.D, bulkProj I.D c = hExpAt I.P (bulkProj I.D p₀) (s • v16 v)) :
    bulkProj I.D (mdlCentre I p₀ s v) = hExpAt I.P (bulkProj I.D p₀) (s • v16 v) := by
  unfold mdlCentre
  split_ifs with h0
  · subst h0
    unfold hExpAt
    have : abxCFt I.P (s • v16 (0 : E7)) (toE6 (bulkProj I.D p₀)) 1 = toE6 (bulkProj I.D p₀) := by
      ext i
      fin_cases i <;> simp [abxCFt, v16]
    rw [this]; simp
  · rw [abx_proj_rotB]
    unfold bulkLift
    rw [dif_pos hex]
    exact hex.choose_spec

theorem mdl_flowDomain_model (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (hs : 0 < s) (v y : E7) {c : ℝ}
    (hcR : I.P.R < c)
    (hex : ∃ c : BulkCover I.D, bulkProj I.D c = hExpAt I.P (bulkProj I.D p₀) (s • v16 v))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ s * infDist (v + t • y) (⋃ Q ∈ mdlLall I.P (bulkProj I.D p₀) s, (Q : Set E7))) :
    ((1 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y)) := by
  have hproj := mdl_proj_centre I p₀ s v hex
  refine mdl_flowDomain I _ _ hcR ?_
  intro t ht
  refine (hseg t ht).trans (mdl_rmin_ge_infDist I.P (bulkProj I.D p₀) _ hs (v + t • y) ?_)
  intro j
  rw [mul_sub, mdl_base_coord]
  have h1 : toE6.symm (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) = hExpAt I.P (bulkProj I.D p₀) (s • v16 v) := by
    rw [Equiv.symm_apply_apply, hproj]
  rw [h1]
  unfold hExpAt
  have h2 := mdl_base_coord I.P s (toE6 (bulkProj I.D p₀)) v 1 j
  simp only [Equiv.symm_apply_apply] at h2 ⊢
  rw [h2]
  simp only [E7.coord_add, E7.coord_smul]
  ring

theorem mdl_chart_rmin (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (hs : 0 < s) (v y : E7)
    (hex : ∃ c : BulkCover I.D, bulkProj I.D c = hExpAt I.P (bulkProj I.D p₀) (s • v16 v))
    (hdom : ((1 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y))) :
    s * infDist (v + y) (⋃ Q ∈ mdlLall I.P (bulkProj I.D p₀) s, (Q : Set E7)) ≤
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s y)) := by
  have hproj := mdl_proj_centre I p₀ s v hex
  have hb := abx_chartUp_base I (mdlCentre I p₀ s v) s y hdom
  have hy' : bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s y) =
      toE6.symm (abxCFt I.P (s • v16 y) (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) 1) := by
    rw [← Equiv.symm_apply_apply toE6 (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s y)), hb]; rfl
  refine mdl_rmin_ge_infDist I.P (bulkProj I.D p₀) _ hs (v + y) ?_
  intro j
  rw [hy', mul_sub, mdl_base_coord]
  have h1 : toE6.symm (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) = hExpAt I.P (bulkProj I.D p₀) (s • v16 v) := by
    rw [Equiv.symm_apply_apply, hproj]
  rw [h1]
  unfold hExpAt
  have h2 := mdl_base_coord I.P s (toE6 (bulkProj I.D p₀)) v 1 j
  simp only [Equiv.symm_apply_apply] at h2 ⊢
  rw [h2]
  simp only [E7.coord_add]
  ring

end Approx
end EinsteinSmallDiameter
