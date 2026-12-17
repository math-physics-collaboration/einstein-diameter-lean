import EinsteinSmallDiameter.MainStatement
import EinsteinSmallDiameter.Construction.Params
import EinsteinSmallDiameter.Construction.HSmooth
import EinsteinSmallDiameter.Construction.Prequantum
import EinsteinSmallDiameter.Construction.PrequantumPL
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux3
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux2
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux1
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytic and generic lemmas of the bulk-bundle route

* `ChargeForm gs F`: (F1) closed, (F2) `Π̂`-equivariant with the orientation character, (F3) near each plane
  `F = G − 2g_s X*Ω` with `G` smooth closed and `X` transverse coordinates oriented by `T_F` (the
  curvature lemma, (i), (ii) with `x = y = 0`).
* `plInt G S`: the integral of a 2-form over a PL 2-chain (affine triangles, standard parametrisation).
-/

open scoped ContDiff Manifold Matrix
open MeasureTheory

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The 2-forms on `H°` considered here. -/
abbrev Form2 := TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2

open Classical in
/-- The value of a 2-form at a point `y ∈ H` on two vectors (`0` off `H°`). -/
noncomputable def formAt (G : Form2) (y : H) (u v : E6) : ℝ :=
  if hy : y ∈ Hcirc then G.val ⟨y, hy⟩ ![u, v] else 0

/-- The standard triangle `{s, t ≥ 0, s + t ≤ 1}`. -/
def stdTri : Set (ℝ × ℝ) := {st | 0 ≤ st.1 ∧ 0 ≤ st.2 ∧ st.1 + st.2 ≤ 1}

/-- `∫_{[p,q,r]} G` for the affine triangle with its standard parametrisation. -/
noncomputable def triInt (G : Form2) (p q r : H) : ℝ :=
  ∫ st in stdTri, formAt G (affComb p q r st.1 st.2) (toE6 q - toE6 p) (toE6 r - toE6 p)

/-- `∫_S G` for a PL 2-chain `S`. -/
noncomputable def plInt (G : Form2) (S : Chain2) : ℝ :=
  (S.map fun T => (T.1 : ℝ) * triInt G T.2.1 T.2.2.1 T.2.2.2).sum

/-- (F2) `g^*G = w(g) G` for all `g ∈ Π̂` (pointwise, with the derivative of the action). -/
def FormEquivariant (G : Form2) : Prop :=
  ∀ (g : Pihat) (y : HcircOpens) (v : Fin 2 → E6),
    G.val (actPihat g y) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) y (v i)) =
      ((wPihat g : ℤ) : ℝ) * G.val y v

/-- `g^*G = G` for all `g ∈ Π` (no condition for the `σ`-types). -/
def FormPiInvariant (G : Form2) : Prop :=
  ∀ (g : Pihat), g.1 ∈ Pi → ∀ (y : HcircOpens) (v : Fin 2 → E6),
    G.val (actPihat g y) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat g) y (v i)) = G.val y v

/-- The pull-back of the solid-angle form `Ω = ⟨x, dx × dx⟩/|x|³` of `ℝ³ ∖ 0` by `X` at `y`, on `u, v`. -/
noncomputable def monoVal (X : H → (Fin 3 → ℝ)) (y : H) (u v : E6) : ℝ :=
  let d := fderiv ℝ (X ∘ toE6.symm) (toE6 y)
  (X y ⬝ᵥ crossProduct (d u) (d v)) / Real.sqrt (X y ⬝ᵥ X y) ^ 3

/-- (F3) at a point `y₀` of the plane `(Fm, a, b, c)`: on a ball around `y₀`,
`F = G − 2 g_s X^*Ω` with `G` smooth and closed and `X` smooth transverse coordinates of the plane
(a submersion with zero set the plane), oriented like `T_F` **at the points of the plane** (only the
local degree at a hit point is used; at points off the plane `ker dX` need not be the left-invariant
tangent distribution, and for `X_P` it is not). Satisfied by the
curvature `F` of the construction with `X = Xpl` (`Tubes.lean`). With `∫_{S²}Ω = 4π` the flux of `F` through a
linking sphere is `−8π g_s` (the curvature lemma, (ii)). -/
def MonopoleChart (gs : ℝ) (F : Form2) (Fm : Fam) (a b c : ℤ) (y₀ : H) : Prop :=
  ∃ ε > 0, ∃ (X : H → (Fin 3 → ℝ)) (G : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ),
    ContDiff ℝ ∞ (X ∘ toE6.symm) ∧ ContDiff ℝ ∞ G ∧
    (∀ y, dist (toE6 y) (toE6 y₀) < ε →
      (X y = 0 ↔ y ∈ plane Fm a b c) ∧ extDeriv G (toE6 y) = 0 ∧
      Function.Surjective (fderiv ℝ (X ∘ toE6.symm) (toE6 y))) ∧
    (∀ y ∈ plane Fm a b c, dist (toE6 y) (toE6 y₀) < ε →
      ∀ u v w : E6, 0 ≤ TF Fm y (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i w) *
        Matrix.det (Matrix.of ![fderiv ℝ (X ∘ toE6.symm) (toE6 y) u,
          fderiv ℝ (X ∘ toE6.symm) (toE6 y) v, fderiv ℝ (X ∘ toE6.symm) (toE6 y) w])) ∧
    ∀ y (hy : y ∈ Hcirc), dist (toE6 y) (toE6 y₀) < ε → ∀ u v : E6,
      F.val ⟨y, hy⟩ ![u, v] = G (toE6 y) ![u, v] - 2 * gs * monoVal X y u v

/-- **The hypotheses on the curvature form** (F1–F3; the curvature lemma, (i), (ii)). -/
structure ChargeForm (gs : ℝ) (F : Form2) : Prop where
  closed : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F = 0
  equivariant : FormEquivariant F
  monopole : ∀ (Fm : Fam) (a b c : ℤ), Fm.par a b c → ∀ y₀ ∈ plane Fm a b c, MonopoleChart gs F Fm a b c y₀

/-- `ω = dy² ∧ dy⁴` (the form `η²⁴`). -/
def IsEta24 (om : Form2) : Prop := ∀ y (v : Fin 2 → E6), om.val y v = EuclideanSpace.proj (1 : Fin 6) (v 0) * EuclideanSpace.proj (3 : Fin 6) (v 1) -
    EuclideanSpace.proj (3 : Fin 6) (v 0) * EuclideanSpace.proj (1 : Fin 6) (v 1)

/-- `ω = dy³ ∧ dy⁵` (the form `η³⁵`). -/
def IsEta35 (om : Form2) : Prop := ∀ y (v : Fin 2 → E6), om.val y v = EuclideanSpace.proj (2 : Fin 6) (v 0) * EuclideanSpace.proj (4 : Fin 6) (v 1) -
    EuclideanSpace.proj (4 : Fin 6) (v 0) * EuclideanSpace.proj (2 : Fin 6) (v 1)

/-- `Π ≤ Π̂`. -/
theorem Pi_le_Pihat : Pi ≤ Pihat := fun _ hx => Subgroup.subset_closure (Or.inl hx)

/-! ### Helper lemmas for the lemmas below: invariance of `triInt` under `Π`,
bookkeeping of identities (`plInt_identChain'`) -/

theorem formAt_act {G : Form2} (hG : FormPiInvariant G) {h : Equiv.Perm H} (hh : h ∈ Pi)
    {A : E6 →L[ℝ] E6} {b : E6} (hz : ∀ z : H, toE6 (h z) = A (toE6 z) + b)
    (hd : ∀ (y : HcircOpens) (v : E6),
      mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat ⟨h, Pi_le_Pihat hh⟩) y v = A v)
    (y : H) (u v : E6) : formAt G (h y) (A u) (A v) = formAt G y u v := by
  by_cases hy : y ∈ Hcirc
  · have hhy : h y ∈ Hcirc := (Pihat_mem_Hcirc_iff (Pi_le_Pihat hh) y).1 hy
    unfold formAt
    rw [dif_pos hy, dif_pos hhy]
    have := hG ⟨h, Pi_le_Pihat hh⟩ hh ⟨y, hy⟩ ![u, v]
    simp only [hd] at this
    have e : actPihat ⟨h, Pi_le_Pihat hh⟩ ⟨y, hy⟩ = ⟨h y, hhy⟩ := Subtype.ext rfl
    rw [e] at this
    refine Eq.trans ?_ this
    congr 1
    funext i; fin_cases i <;> rfl
  · have hhy : h y ∉ Hcirc := fun H' => hy ((Pihat_mem_Hcirc_iff (Pi_le_Pihat hh) y).2 H')
    unfold formAt
    rw [dif_neg hy, dif_neg hhy]

theorem triInt_act {G : Form2} (hG : FormPiInvariant G) {h : Equiv.Perm H} (hh : h ∈ Pi)
    (p q r : H) : triInt G (h p) (h q) (h r) = triInt G p q r := by
  obtain ⟨A, b, hz, hd⟩ := actPihat_mfderiv ⟨h, Pi_le_Pihat hh⟩
  have hz' : ∀ z : H, toE6 (h z) = A (toE6 z) + b := hz
  unfold triInt
  congr 1
  funext st
  rw [← affComb_map hz', toE6_sub_map hz', toE6_sub_map hz']
  exact formAt_act hG hh hz' hd _ _ _

theorem plInt_flatMap (G : Form2) {α : Type*} (l : List α) (f : α → Chain2) :
    plInt G (l.flatMap f) = (l.map fun d => plInt G (f d)).sum := by
  unfold plInt
  induction l with
  | nil => simp
  | cons d l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem plInt_translate {G : Form2} (hG : FormPiInvariant G) {h : Equiv.Perm H} (hh : h ∈ Pi)
    (s : ℤ) (l : List (H × H × H)) :
    plInt G (l.map fun T => (s, h T.1, h T.2.1, h T.2.2)) = s * plInt G (l.map fun T => (1, T)) := by
  unfold plInt
  simp only [List.map_map, Function.comp_def, triInt_act hG hh]
  rw [← List.sum_map_mul_left]
  simp

theorem list_group_sum {α : Type*} (l : List α) (f : α → Fin 30) (c : α → ℤ) (w : Fin 30 → ℝ) :
    (l.map fun d => (c d : ℝ) * w (f d)).sum =
      ∑ j, (((l.filter fun d => f d = j).map c).sum : ℤ) * w j := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have : ∀ j : Fin 30, (((if f d = j then d :: l.filter fun d => f d = j else l.filter fun d => f d = j).map c).sum : ℤ)
        = (if f d = j then c d else 0) + ((l.filter fun d => f d = j).map c).sum := by
      intro j; by_cases h : f d = j <;> simp [h]
    simp only [decide_eq_true_eq, this, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (f d)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp

theorem plInt_identChain' {F : Form2} (hF : FormPiInvariant F) (k : Fin 20) :
    plInt F (identChain k) = ∑ j, (CK k j : ℝ) * plInt F (discChain j) := by
  unfold identChain
  rw [plInt_flatMap]
  have : ∀ d ∈ identData k, plInt F ((discTris d.2.1).map fun T =>
      (d.1, normalWord d.2.2 T.1, normalWord d.2.2 T.2.1, normalWord d.2.2 T.2.2))
      = (d.1 : ℝ) * plInt F (discChain d.2.1) := by
    intro d _
    exact plInt_translate hF (normalWord_mem _) d.1 _
  rw [List.map_congr_left this, list_group_sum (identData k) (fun d => d.2.1) (fun d => d.1)
    (fun j => plInt F (discChain j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ident_rows k j]

theorem volume_stdTri : volume stdTri = ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet stdTri := by
    unfold stdTri
    have h1 : MeasurableSet {st : ℝ × ℝ | 0 ≤ st.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {st : ℝ × ℝ | 0 ≤ st.2} := measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet {st : ℝ × ℝ | st.1 + st.2 ≤ 1} :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    exact h1.inter (h2.inter h3)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' stdTri) = if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (1 - x) else 0 := by
    intro x
    by_cases hx : 0 ≤ x ∧ x ≤ 1
    · rw [if_pos hx]
      have : Prod.mk x ⁻¹' stdTri = Set.Icc 0 (1 - x) := by
        ext t; simp only [stdTri, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]; constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨hx.1, h1, by linarith⟩
      rw [this, Real.volume_Icc]; simp
    · rw [if_neg hx]
      have : Prod.mk x ⁻¹' stdTri = ∅ := by
        ext t; simp only [stdTri, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, h2⟩; exact hx ⟨h0, by linarith⟩
      rw [this]; simp
  simp only [this]
  have e : (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal (1 - x) else 0) =
      Set.indicator (Set.Icc (0:ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) := by
    funext x; simp [Set.indicator, Set.mem_Icc]
  rw [e, lintegral_indicator measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by simp [hx.2]

theorem volume_level_null (a b p : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    volume {st : ℝ × ℝ | ∃ n : ℤ, p + st.1 * a + st.2 * b = n} = 0 := by
  have : {st : ℝ × ℝ | ∃ n : ℤ, p + st.1 * a + st.2 * b = n} =
      ⋃ n : ℤ, {st : ℝ × ℝ | p + st.1 * a + st.2 * b = n} := by ext; simp
  rw [this]
  refine measure_iUnion_null fun n => ?_
  let φ : ℝ × ℝ →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ
  have hφ : φ ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 (1, 0)
    have h2 := LinearMap.congr_fun h0 (0, 1)
    simp [φ] at h1 h2
    rcases h with h | h <;> simp_all
  have hk : (LinearMap.ker φ) ≠ ⊤ := by
    intro hk
    apply hφ
    ext x <;> simp [LinearMap.ker_eq_top.1 hk]
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ × ℝ, p + z0.1 * a + z0.2 * b = n := by
    rcases h with h | h
    · exact ⟨((n - p) / a, 0), by field_simp; ring⟩
    · exact ⟨(0, (n - p) / b), by field_simp; ring⟩
  have : {st : ℝ × ℝ | p + st.1 * a + st.2 * b = n} = (fun x => -z0 + x) ⁻¹' (LinearMap.ker φ : Set (ℝ × ℝ)) := by
    ext st
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, φ,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    constructor <;> intro e <;> nlinarith [hz0]
  rw [this, measure_preimage_add]
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  exact Measure.addHaar_submodule _ _ hk

/-- `om = dy^i ∧ dy^k` (coordinates `i, k : Fin 6`). -/
def IsEtaIK (om : Form2) (i k : Fin 6) : Prop := ∀ y (v : Fin 2 → E6),
  om.val y v = EuclideanSpace.proj i (v 0) * EuclideanSpace.proj k (v 1) -
    EuclideanSpace.proj k (v 0) * EuclideanSpace.proj i (v 1)

open Classical in
/-- For `om = dy^i ∧ dy^k` with every plane contained in `{y^i ∈ ℤ} ∪ {y^k ∈ ℤ}`, the integral over
EVERY affine triangle (also one leaving `H°`) is the projected signed area. -/
theorem triInt_eta {om : Form2} {i k : Fin 6} (hω : IsEtaIK om i k)
    (hP : ∀ y ∈ planeSet, (∃ n : ℤ, toE6 y i = n) ∨ (∃ n : ℤ, toE6 y k = n)) (p q r : H) :
    triInt om p q r = (1 / 2) * ((toE6 q i - toE6 p i) * (toE6 r k - toE6 p k) -
      (toE6 q k - toE6 p k) * (toE6 r i - toE6 p i)) := by
  set c : ℝ := (toE6 q i - toE6 p i) * (toE6 r k - toE6 p k) -
      (toE6 q k - toE6 p k) * (toE6 r i - toE6 p i) with hc
  have hform : ∀ (y : H) (u v : E6), formAt om y u v = if y ∈ Hcirc then (u i * v k - u k * v i) else 0 := by
    intro y u v
    unfold formAt
    split_ifs with h
    · refine (hω ⟨y, h⟩ ![u, v]).trans ?_
      simp
    · rfl
  have hcoord : ∀ s t : ℝ, ∀ j : Fin 6, toE6 (affComb p q r s t) j =
      toE6 p j + s * (toE6 q j - toE6 p j) + t * (toE6 r j - toE6 p j) := by
    intro s t j; rw [toE6_affComb]; simp
  unfold triInt
  by_cases hc0 : c = 0
  · have : ∀ st : ℝ × ℝ, formAt om (affComb p q r st.1 st.2) (toE6 q - toE6 p) (toE6 r - toE6 p) = 0 := by
      intro st
      rw [hform]; split_ifs
      · simpa using hc0
      · rfl
    simp only [this, integral_zero, hc0, mul_zero]
  · have hi : toE6 q i - toE6 p i ≠ 0 ∨ toE6 r i - toE6 p i ≠ 0 := by
      by_contra h; push_neg at h; apply hc0; rw [hc, h.1, h.2]; ring
    have hk : toE6 q k - toE6 p k ≠ 0 ∨ toE6 r k - toE6 p k ≠ 0 := by
      by_contra h; push_neg at h; apply hc0; rw [hc, h.1, h.2]; ring
    have hn1 := volume_level_null _ _ (toE6 p i) hi
    have hn2 := volume_level_null _ _ (toE6 p k) hk
    have hae : ∀ᵐ st ∂(volume : Measure (ℝ × ℝ)), st ∉
        ({st : ℝ × ℝ | ∃ n : ℤ, toE6 p i + st.1 * (toE6 q i - toE6 p i) + st.2 * (toE6 r i - toE6 p i) = n} ∪
         {st : ℝ × ℝ | ∃ n : ℤ, toE6 p k + st.1 * (toE6 q k - toE6 p k) + st.2 * (toE6 r k - toE6 p k) = n}) := by
      exact measure_eq_zero_iff_ae_notMem.1 (measure_union_null hn1 hn2)
    have hint : (fun st : ℝ × ℝ => formAt om (affComb p q r st.1 st.2) (toE6 q - toE6 p) (toE6 r - toE6 p))
        =ᵐ[volume] fun _ => c := by
      filter_upwards [hae] with st hst
      rw [hform, if_pos]
      · simp [hc]
      · intro hpl
        rcases hP _ hpl with ⟨n, hn⟩ | ⟨n, hn⟩
        · rw [hcoord] at hn; exact hst (Or.inl ⟨n, by linarith⟩)
        · rw [hcoord] at hn; exact hst (Or.inr ⟨n, by linarith⟩)
    rw [integral_congr_ae (ae_restrict_of_ae hint), setIntegral_const]
    simp [Measure.real, volume_stdTri]

theorem planeSet_coord_24 : ∀ y ∈ planeSet, (∃ n : ℤ, toE6 y 1 = n) ∨ (∃ n : ℤ, toE6 y 3 = n) := by
  rintro y ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Set.mem_ofPred_eq] at hy
  · exact Or.inr ⟨a, by simpa using hy.1⟩
  · exact Or.inl ⟨a, by simpa using hy.1⟩
  · exact Or.inl ⟨a, by simpa using hy.1⟩
  · exact Or.inr ⟨b, by simpa using hy.2.1⟩

theorem planeSet_coord_35 : ∀ y ∈ planeSet, (∃ n : ℤ, toE6 y 2 = n) ∨ (∃ n : ℤ, toE6 y 4 = n) := by
  rintro y ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Set.mem_ofPred_eq] at hy
  · exact Or.inr ⟨b, by simpa using hy.2.1⟩
  · exact Or.inl ⟨b, by simpa using hy.2.1⟩
  · exact Or.inr ⟨b, by simpa using hy.2.1⟩
  · exact Or.inl ⟨a, by simpa using hy.1⟩

theorem triInt_eta_w {om : Form2} {i k : Fin 6} (hω : IsEtaIK om i k)
    (hP : ∀ y ∈ planeSet, (∃ n : ℤ, toE6 y i = n) ∨ (∃ n : ℤ, toE6 y k = n)) (p q r : H) :
    triInt om p q r = wIK i k q r - wIK i k p r + wIK i k p q := by
  rw [triInt_eta hω hP]; unfold wIK; ring

open Classical in
/-- The signed indicator of the oriented edge `a → b` at `(x, y)`. -/
noncomputable def edgeInd (a b x y : H) : ℤ :=
  (if a = x ∧ b = y then 1 else 0) - (if a = y ∧ b = x then 1 else 0)

open Classical in
theorem edgeInd_sum (w : H → H → ℝ) (hw : ∀ x y, w y x = - w x y) (V : Finset H)
    {a b : H} (ha : a ∈ V) (hb : b ∈ V) :
    ∑ x ∈ V, ∑ y ∈ V, ((edgeInd a b x y : ℤ) : ℝ) * w x y = 2 * w a b := by
  have e1 : ∑ x ∈ V, ∑ y ∈ V, (if a = x ∧ b = y then w x y else 0) = w a b := by
    simp [ite_and, Finset.sum_ite_eq, ha, hb]
  have e2 : ∑ x ∈ V, ∑ y ∈ V, (if a = y ∧ b = x then w x y else 0) = w b a := by
    simp only [ite_and]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, ha, hb]
  have : ∀ x y, ((edgeInd a b x y : ℤ) : ℝ) * w x y
      = (if a = x ∧ b = y then w x y else 0) - (if a = y ∧ b = x then w x y else 0) := by
    intro x y; unfold edgeInd; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, e1, e2, hw a b]; ring

open Classical in
theorem edgeCoeff_cons (T : ℤ × H × H × H) (S : Chain2) (x y : H) :
    Chain2.edgeCoeff (T :: S) x y = T.1 * (edgeInd T.2.2.1 T.2.2.2 x y - edgeInd T.2.1 T.2.2.2 x y +
      edgeInd T.2.1 T.2.2.1 x y) + Chain2.edgeCoeff S x y := by
  simp [Chain2.edgeCoeff, edgeInd, List.map_cons, List.sum_cons]

open Classical in
/-- The sum of a function of oriented edges over the double sum against the boundary coefficients:
`Σ_{x,y} ∂S(x,y) w(x,y) = 2 Σ_T s_T (w(q,r) − w(p,r) + w(p,q))` for antisymmetric `w`. -/
theorem edge_sum (w : H → H → ℝ) (hw : ∀ x y, w y x = - w x y) (V : Finset H) :
    ∀ S : Chain2, (∀ T ∈ S, T.2.1 ∈ V ∧ T.2.2.1 ∈ V ∧ T.2.2.2 ∈ V) →
      ∑ x ∈ V, ∑ y ∈ V, ((Chain2.edgeCoeff S x y : ℤ) : ℝ) * w x y =
        2 * (S.map fun T => (T.1 : ℝ) * (w T.2.2.1 T.2.2.2 - w T.2.1 T.2.2.2 + w T.2.1 T.2.2.1)).sum := by
  intro S
  induction S with
  | nil => intro _; simp [Chain2.edgeCoeff]
  | cons T S ih =>
    intro hV
    have hS := ih (fun T' hT' => hV T' (List.mem_cons_of_mem _ hT'))
    obtain ⟨hp, hq, hr⟩ := hV T (List.mem_cons_self ..)
    have k1 := edgeInd_sum w hw V hq hr
    have k2 := edgeInd_sum w hw V hp hr
    have k3 := edgeInd_sum w hw V hp hq
    simp only [edgeCoeff_cons, List.map_cons, List.sum_cons]
    have : ∀ x y, (((T.1 * (edgeInd T.2.2.1 T.2.2.2 x y - edgeInd T.2.1 T.2.2.2 x y +
      edgeInd T.2.1 T.2.2.1 x y) + Chain2.edgeCoeff S x y : ℤ) : ℝ)) * w x y =
        (T.1 : ℝ) * (((edgeInd T.2.2.1 T.2.2.2 x y : ℤ) : ℝ) * w x y - ((edgeInd T.2.1 T.2.2.2 x y : ℤ) : ℝ) * w x y +
          ((edgeInd T.2.1 T.2.2.1 x y : ℤ) : ℝ) * w x y) + ((Chain2.edgeCoeff S x y : ℤ) : ℝ) * w x y := by
      intro x y; push_cast; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, k1, k2, k3, hS]
    ring

open Classical in
theorem plInt_eta_closed_aux {om : Form2} {i k : Fin 6} (hω : IsEtaIK om i k)
    (hP : ∀ y ∈ planeSet, (∃ n : ℤ, toE6 y i = n) ∨ (∃ n : ℤ, toE6 y k = n)) {S : Chain2}
    (hS : S.IsClosed) : plInt om S = 0 := by
  let V : Finset H := (S.flatMap fun T => [T.2.1, T.2.2.1, T.2.2.2]).toFinset
  have hV : ∀ T ∈ S, T.2.1 ∈ V ∧ T.2.2.1 ∈ V ∧ T.2.2.2 ∈ V := by
    intro T hT
    simp only [V, List.mem_toFinset, List.mem_flatMap]
    exact ⟨⟨T, hT, by simp⟩, ⟨T, hT, by simp⟩, ⟨T, hT, by simp⟩⟩
  have h := edge_sum (wIK i k) (wIK_neg i k) V S hV
  simp only [hS _ _, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h
  unfold plInt
  have e : (S.map fun T => (T.1 : ℝ) * triInt om T.2.1 T.2.2.1 T.2.2.2) =
      S.map fun T => (T.1 : ℝ) * (wIK i k T.2.2.1 T.2.2.2 - wIK i k T.2.1 T.2.2.2 + wIK i k T.2.1 T.2.2.1) :=
    List.map_congr_left fun T _ => by rw [triInt_eta_w hω hP]
  rw [e]
  linarith

theorem plInt_eta_closed' {om24 om35 : Form2} (h24 : IsEta24 om24) (h35 : IsEta35 om35) {S : Chain2}
    (hS : S.IsClosed) : plInt om24 S = 0 ∧ plInt om35 S = 0 :=
  ⟨plInt_eta_closed_aux (i := 1) (k := 3) h24 planeSet_coord_24 hS,
   plInt_eta_closed_aux (i := 2) (k := 4) h35 planeSet_coord_35 hS⟩

theorem plInt_discChain_eta {om : Form2} {i k : Fin 6} (hω : IsEtaIK om i k)
    (hP : ∀ y ∈ planeSet, (∃ n : ℤ, toE6 y i = n) ∨ (∃ n : ℤ, toE6 y k = n)) (j : Fin 30) :
    plInt om (discChain j) = etaSum (discTris j) i k := by
  unfold plInt discChain etaSum
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun T _ => ?_
  simp [Function.comp_def, triInt_eta_w hω hP]

theorem plInt_eta_disc' {om24 om35 : Form2} (h24 : IsEta24 om24) (h35 : IsEta35 om35) (j : Fin 30) :
    plInt om24 (discChain j) = L24 j ∧ plInt om35 (discChain j) = L35 j := by
  rw [plInt_discChain_eta (i := 1) (k := 3) h24 planeSet_coord_24,
    plInt_discChain_eta (i := 2) (k := 4) h35 planeSet_coord_35]
  exact etaSum_disc j

theorem isCompact_stdTri : IsCompact stdTri := by
  have hc : IsClosed stdTri :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)) |>.of_isClosed_subset hc ?_
  rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

theorem affComb_mem_triSet {p q r : H} {st : ℝ × ℝ} (h : st ∈ stdTri) :
    affComb p q r st.1 st.2 ∈ triSet p q r := ⟨st.1, st.2, h.1, h.2.1, h.2.2, rfl⟩

theorem continuous_toE6_affComb (p q r : H) :
    Continuous fun st : ℝ × ℝ => toE6 (affComb p q r st.1 st.2) := by
  have : (fun st : ℝ × ℝ => toE6 (affComb p q r st.1 st.2)) =
      fun st => toE6 p + st.1 • (toE6 q - toE6 p) + st.2 • (toE6 r - toE6 p) := by
    funext st; exact toE6_affComb p q r st.1 st.2
  rw [this]
  fun_prop

open Classical in
/-- The integrand of `triInt` is integrable on a triangle contained in `H°` (continuity, compactness). -/
theorem integrableOn_formAt (G : Form2) {p q r : H} (h : triSet p q r ⊆ Hcirc) (u v : E6) :
    IntegrableOn (fun st : ℝ × ℝ => formAt G (affComb p q r st.1 st.2) u v) stdTri := by
  have hc := smoothForm_continuousOn G ![u, v]
  have hcomp : ContinuousOn (fun st : ℝ × ℝ =>
      (if h : toE6.symm (toE6 (affComb p q r st.1 st.2)) ∈ Hcirc then
        G.val ⟨toE6.symm (toE6 (affComb p q r st.1 st.2)), h⟩ ![u, v] else 0)) stdTri :=
    hc.comp (continuous_toE6_affComb p q r).continuousOn fun st hst =>
      ⟨_, h (affComb_mem_triSet hst), rfl⟩
  refine (hcomp.integrableOn_compact isCompact_stdTri).congr_fun (fun st _ => ?_) isCompact_stdTri.isClosed.measurableSet
  simp only [Equiv.symm_apply_apply]
  rfl

theorem formAt_lin (a b c : ℝ) (G₁ G₂ G₃ : Form2) (y : H) (u v : E6) :
    formAt (a • G₁ + b • G₂ + c • G₃) y u v = a * formAt G₁ y u v + b * formAt G₂ y u v + c * formAt G₃ y u v := by
  unfold formAt
  by_cases hy : y ∈ Hcirc
  · simp only [dif_pos hy]
    rfl
  · simp [dif_neg hy]

theorem triInt_linear {p q r : H} (h : triSet p q r ⊆ Hcirc) (a b c : ℝ) (G₁ G₂ G₃ : Form2) :
    triInt (a • G₁ + b • G₂ + c • G₃) p q r = a * triInt G₁ p q r + b * triInt G₂ p q r + c * triInt G₃ p q r := by
  unfold triInt
  simp only [formAt_lin]
  have i1 := integrableOn_formAt G₁ h (toE6 q - toE6 p) (toE6 r - toE6 p)
  have i2 := integrableOn_formAt G₂ h (toE6 q - toE6 p) (toE6 r - toE6 p)
  have i3 := integrableOn_formAt G₃ h (toE6 q - toE6 p) (toE6 r - toE6 p)
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · exact i1.const_mul a
  · exact i2.const_mul b
  · exact (i1.const_mul a).add (i2.const_mul b)
  · exact i3.const_mul c

theorem plInt_linear' {S : Chain2} (hSH : S.InHcirc) (a b c : ℝ) (G₁ G₂ G₃ : Form2) :
    plInt (a • G₁ + b • G₂ + c • G₃) S = a * plInt G₁ S + b * plInt G₂ S + c * plInt G₃ S := by
  induction S with
  | nil => simp [plInt]
  | cons T S ih =>
    have hT : triSet T.2.1 T.2.2.1 T.2.2.2 ⊆ Hcirc := hSH T (List.mem_cons_self ..)
    have hS : Chain2.InHcirc S := fun T' hT' => hSH T' (List.mem_cons_of_mem _ hT')
    have := ih hS
    simp only [plInt, List.map_cons, List.sum_cons] at this ⊢
    rw [this, triInt_linear hT]
    ring

/-- Signs of the diagonal linear part of an element of `Π̂` on the coordinates `y²,…,y⁵`:
`e₂e₄ = e₃e₅ = w(g)` (the lemma on the groups `Π ⊂ Π̂`, (b)). -/
theorem pihat_coord_signs {g : Equiv.Perm H} (hg : g ∈ Pihat) :
    ∃ e2 e3 e4 e5 : ℝ, e2 * e4 = ((wPihat ⟨g, hg⟩ : ℤˣ) : ℤ) ∧ e3 * e5 = ((wPihat ⟨g, hg⟩ : ℤˣ) : ℤ) ∧
      ∀ z : H, (g z).y2 - (g 1).y2 = e2 * z.y2 ∧ (g z).y3 - (g 1).y3 = e3 * z.y3 ∧
        (g z).y4 - (g 1).y4 = e4 * z.y4 ∧ (g z).y5 - (g 1).y5 = e5 * z.y5 := by
  classical
  have hPi := mem_Pi_iff_linSign hg
  obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hg
  rw [linSign_LQ] at hPi
  have hw : (wPihat ⟨L γ * Q k, hg⟩ : ℤˣ) = if L γ * Q k ∈ Pi then 1 else -1 := by simp [wPihat]
  rw [hw]
  cases k
  · have hP := hPi
    simp only [sg] at hP
    rw [if_pos (hP.2 (by norm_num))]
    refine ⟨1,1,1,1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_pos (hP.2 (by norm_num))]
    refine ⟨-1,1,-1,1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_pos (hP.2 (by norm_num))]
    refine ⟨1,-1,1,-1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_pos (hP.2 (by norm_num))]
    refine ⟨-1,-1,-1,-1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_neg (fun h => by have := hP.1 h; norm_num at this)]
    refine ⟨1,1,-1,-1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_neg (fun h => by have := hP.1 h; norm_num at this)]
    refine ⟨-1,1,1,-1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_neg (fun h => by have := hP.1 h; norm_num at this)]
    refine ⟨1,-1,-1,1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring
  · have hP := hPi
    simp only [sg] at hP
    rw [if_neg (fun h => by have := hP.1 h; norm_num at this)]
    refine ⟨-1,-1,1,1, by norm_num, by norm_num, fun z => ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp [Equiv.Perm.mul_apply, L_apply, Q, sv, gA, sv1, sv2, sv3, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring

theorem toE6_one : toE6 (1 : H) = 0 := by
  ext i; fin_cases i <;> rfl

theorem etaIK_equivariant {om : Form2} {i k : Fin 6} (hom : IsEtaIK om i k)
    (hsg : ∀ g : Pihat, ∃ ei ek : ℝ, ei * ek = ((wPihat g : ℤ) : ℝ) ∧
      ∀ (A : E6 →L[ℝ] E6) (b : E6), (∀ z : H, toE6 (g.1 z) = A (toE6 z) + b) →
        ∀ u : E6, A u i = ei * u i ∧ A u k = ek * u k) :
    FormEquivariant om := by
  intro g y v
  obtain ⟨A, b, hz, hd⟩ := actPihat_mfderiv g
  obtain ⟨ei, ek, hw, hA⟩ := hsg g
  simp only [hd]
  rw [hom, hom]
  obtain ⟨a0, a1⟩ := hA A b hz (v 0)
  obtain ⟨b0, b1⟩ := hA A b hz (v 1)
  simp only [EuclideanSpace.proj, PiLp.proj_apply] at *
  rw [a0, a1, b0, b1, ← hw]
  ring

theorem hsg_of_signs (j₁ j₂ : Fin 6)
    (hs : ∀ g : Pihat, ∃ e₁ e₂ : ℝ, e₁ * e₂ = ((wPihat g : ℤ) : ℝ) ∧ ∀ z : H,
      toE6 (g.1 z) j₁ - toE6 (g.1 1) j₁ = e₁ * toE6 z j₁ ∧ toE6 (g.1 z) j₂ - toE6 (g.1 1) j₂ = e₂ * toE6 z j₂)
    (g : Pihat) : ∃ ei ek : ℝ, ei * ek = ((wPihat g : ℤ) : ℝ) ∧
      ∀ (A : E6 →L[ℝ] E6) (b : E6), (∀ z : H, toE6 (g.1 z) = A (toE6 z) + b) →
        ∀ u : E6, A u j₁ = ei * u j₁ ∧ A u j₂ = ek * u j₂ := by
  obtain ⟨e₁, e₂, hw, hc⟩ := hs g
  refine ⟨e₁, e₂, hw, fun A b hz u => ?_⟩
  have h1 := hz (toE6.symm u)
  have h0 := hz 1
  rw [toE6_one, map_zero, zero_add] at h0
  have hu : toE6 (toE6.symm u) = u := by simp
  rw [hu] at h1
  obtain ⟨c1, c2⟩ := hc (toE6.symm u)
  rw [hu] at c1 c2
  rw [h1, h0] at c1 c2
  constructor
  · simp at c1 ⊢; linarith
  · simp at c2 ⊢; linarith

theorem eta_equivariant' {om24 om35 : Form2} (h24 : IsEta24 om24) (h35 : IsEta35 om35) :
    FormEquivariant om24 ∧ FormEquivariant om35 ∧
      TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 om24 = 0 ∧ TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 om35 = 0 := by
  have s24 : ∀ g : Pihat, ∃ e₁ e₂ : ℝ, e₁ * e₂ = ((wPihat g : ℤ) : ℝ) ∧ ∀ z : H,
      toE6 (g.1 z) 1 - toE6 (g.1 1) 1 = e₁ * toE6 z 1 ∧ toE6 (g.1 z) 3 - toE6 (g.1 1) 3 = e₂ * toE6 z 3 := by
    intro g
    obtain ⟨e2, e3, e4, e5, hw24, hw35, hc⟩ := pihat_coord_signs g.2
    exact ⟨e2, e4, hw24, fun z => ⟨by simpa using (hc z).1, by simpa using (hc z).2.2.1⟩⟩
  have s35 : ∀ g : Pihat, ∃ e₁ e₂ : ℝ, e₁ * e₂ = ((wPihat g : ℤ) : ℝ) ∧ ∀ z : H,
      toE6 (g.1 z) 2 - toE6 (g.1 1) 2 = e₁ * toE6 z 2 ∧ toE6 (g.1 z) 4 - toE6 (g.1 1) 4 = e₂ * toE6 z 4 := by
    intro g
    obtain ⟨e2, e3, e4, e5, hw24, hw35, hc⟩ := pihat_coord_signs g.2
    exact ⟨e3, e5, hw35, fun z => ⟨by simpa using (hc z).2.1, by simpa using (hc z).2.2.2⟩⟩
  have closed : ∀ (om : Form2) (i k : Fin 6), IsEtaIK om i k → TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 om = 0 := by
    intro om i k hom
    apply TauCeti.SmoothBundleForm.ext
    intro x v
    have := mextDeriv_opens_const om.val (fun y y' v => by
      have h1 := hom y v; have h2 := hom y' v; exact h1.trans h2.symm) x
    simpa using congrArg (fun F => F v) this
  exact ⟨etaIK_equivariant h24 (hsg_of_signs 1 3 s24), etaIK_equivariant h35 (hsg_of_signs 2 4 s35),
    closed _ 1 3 h24, closed _ 2 4 h35⟩

/-! ### `flux_cone`, stage A/B: the cone faces cancel -/

theorem formAt_swap (G : Form2) (y : H) (u v : E6) : formAt G y v u = - formAt G y u v := by
  unfold formAt
  by_cases hy : y ∈ Hcirc
  · simp only [dif_pos hy]
    have := (G.val ⟨y, hy⟩).map_swap ![u, v] (i := 0) (j := 1) (by decide)
    have e : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    exact (congrArg (fun w => (G.val ⟨y, hy⟩).toAlternatingMap w) e.symm).trans this
  · simp [dif_neg hy]

theorem affComb_swap (p q r : H) (s t : ℝ) : affComb p r q s t = affComb p q r t s := by
  ext <;> simp [affComb] <;> ring

/-- Swapping two vertices of a triangle changes the sign of its integral. -/
theorem triInt_swap (G : Form2) (p q r : H) : triInt G p r q = - triInt G p q r := by
  unfold triInt
  have e : ∀ st : ℝ × ℝ, formAt G (affComb p r q st.1 st.2) (toE6 r - toE6 p) (toE6 q - toE6 p) =
      - formAt G (affComb p q r st.swap.1 st.swap.2) (toE6 q - toE6 p) (toE6 r - toE6 p) := by
    intro st
    rw [affComb_swap, formAt_swap]
    rfl
  simp only [e, integral_neg]
  congr 1
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hpre : Prod.swap ⁻¹' stdTri = stdTri := by
    ext st; simp only [Set.mem_preimage, stdTri, Set.mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩
  have := hsw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun st : ℝ × ℝ => formAt G (affComb p q r st.1 st.2) (toE6 q - toE6 p) (toE6 r - toE6 p)) stdTri
  rw [hpre] at this
  exact this

open Classical in
/-- **Stage A/B of `flux_cone`**: for a closed chain `S` and any apex `c`,
`∫_S F = Σ_T s_T ∫_{∂[c,T]} F`, where `∂[c,p,q,r] = [p,q,r] − [c,q,r] + [c,p,r] − [c,p,q]`
(the cone faces cancel in pairs because `S` is closed; pure bookkeeping, no hypothesis on `F`).
What remains for `flux_cone` is the per-tetrahedron statement: for each triangle `T = (s, p, q, r)` of `S`,
`triInt F p q r − triInt F c q r + triInt F c p r − triInt F c p q = −8π g_s · Σ_{hits (i,·,y) of T} sign T_F(y)`
(Stokes on the tetrahedron `[c,p,q,r]` for the closed form `F` off the planes, excision of the hit points). -/
theorem plInt_cone_boundary (F : Form2) (c : H) {S : Chain2} (hS : S.IsClosed) :
    plInt F S = (S.map fun T => (T.1 : ℝ) * (triInt F T.2.1 T.2.2.1 T.2.2.2 - triInt F c T.2.2.1 T.2.2.2 +
      triInt F c T.2.1 T.2.2.2 - triInt F c T.2.1 T.2.2.1)).sum := by
  let V : Finset H := (S.flatMap fun T => [T.2.1, T.2.2.1, T.2.2.2]).toFinset
  have hV : ∀ T ∈ S, T.2.1 ∈ V ∧ T.2.2.1 ∈ V ∧ T.2.2.2 ∈ V := by
    intro T hT
    simp only [V, List.mem_toFinset, List.mem_flatMap]
    exact ⟨⟨T, hT, by simp⟩, ⟨T, hT, by simp⟩, ⟨T, hT, by simp⟩⟩
  have h := edge_sum (fun x y => triInt F c x y) (fun x y => triInt_swap F c x y) V S hV
  simp only [hS _ _, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h
  unfold plInt
  have e : (S.map fun T => (T.1 : ℝ) * (triInt F T.2.1 T.2.2.1 T.2.2.2 - triInt F c T.2.2.1 T.2.2.2 +
      triInt F c T.2.1 T.2.2.2 - triInt F c T.2.1 T.2.2.1)) =
      S.map fun T => (T.1 : ℝ) * triInt F T.2.1 T.2.2.1 T.2.2.2 -
        (T.1 : ℝ) * (triInt F c T.2.2.1 T.2.2.2 - triInt F c T.2.1 T.2.2.2 + triInt F c T.2.1 T.2.2.1) :=
    List.map_congr_left fun T _ => by ring
  have hsub : ∀ (l : Chain2) (f g : ℤ × H × H × H → ℝ),
      (l.map fun T => f T - g T).sum = (l.map f).sum - (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a l ih => simp [List.sum_cons, ih]; ring
  rw [e, hsub S (fun T => (T.1 : ℝ) * triInt F T.2.1 T.2.2.1 T.2.2.2)
    (fun T => (T.1 : ℝ) * (triInt F c T.2.2.1 T.2.2.2 - triInt F c T.2.1 T.2.2.2 + triInt F c T.2.1 T.2.2.1))]
  linarith

/-- **Lemma (P4/P7).** The period of `F` on an identity is the `CK`-combination of the disc periods
(`Π`-invariance of `F` and of orientations: `∫_{h·D} F = ∫_D h^*F = ∫_D F`, and `ident_rows`). -/
theorem plInt_identChain {F : Form2} (hF : FormPiInvariant F) (k : Fin 20) :
    plInt F (identChain k) = ∑ j, (CK k j : ℝ) * plInt F (discChain j) :=
  plInt_identChain' hF k

/-- **Lemma (P1/P7, computation).** The disc periods of `η²⁴`, `η³⁵` are `L24`, `L35` (integrals of
constant forms over affine triangles are projected areas; exact computation). -/
theorem plInt_eta_disc {ω₂₄ ω₃₅ : Form2} (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) (j : Fin 30) :
    plInt ω₂₄ (discChain j) = L24 j ∧ plInt ω₃₅ (discChain j) = L35 j :=
  plInt_eta_disc' h24 h35 j

/-- **Lemma (P7).** `η²⁴`, `η³⁵` have zero periods on closed PL 2-cycles (they are exact on `H`:
`d(y² dy⁴)`, Stokes on triangles). -/
theorem plInt_eta_closed {ω₂₄ ω₃₅ : Form2} (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) {S : Chain2}
    (hS : S.IsClosed) : plInt ω₂₄ S = 0 ∧ plInt ω₃₅ S = 0 :=
  plInt_eta_closed' h24 h35 hS

/-- **Lemma (P7, routine).** Linearity of `plInt` in the form on chains in `H°` (the integrands are continuous
on the compact triangles, hence integrable). -/
theorem plInt_linear {S : Chain2} (hSH : S.InHcirc) (a b c : ℝ) (G₁ G₂ G₃ : Form2) :
    plInt (a • G₁ + b • G₂ + c • G₃) S = a * plInt G₁ S + b * plInt G₂ S + c * plInt G₃ S :=
  plInt_linear' hSH a b c G₁ G₂ G₃

/-- **Lemma (P7, routine).** `η²⁴`, `η³⁵` are `Π̂`-equivariant (closed, `Π`-invariant, `σ`-odd): the linear
parts of the elements of `Π̂` are `v ↦ g v + (shear terms in the directions 1, 6)`, and `g_k` multiplies
`dy²∧dy⁴`, `dy³∧dy⁵` by `g₂g₄`, `g₃g₅` (the lemma on the groups `Π ⊂ Π̂`, (b)). -/
theorem eta_equivariant {ω₂₄ ω₃₅ : Form2} (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) :
    FormEquivariant ω₂₄ ∧ FormEquivariant ω₃₅ ∧
      TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 ω₂₄ = 0 ∧ TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 ω₃₅ = 0 :=
  eta_equivariant' h24 h35

/-- The action of `Π` on `H°` (restriction of `actPihat`). -/
def actPi : Pi →* Equiv.Perm HcircOpens := actPihat.comp (Subgroup.inclusion Pi_le_Pihat)

/-! `equivariant_prequantisation` (the engine) is proved, from two stated lemmas, as
`equivariant_prequantisation'` in `Construction/PrequantumEngine.lean`, which imports this file. -/

/-- `σ` as an element of `Π̂`. -/
def sigmaHat : Pihat := ⟨sigma, Subgroup.subset_closure (Or.inr rfl)⟩

/-- **Lemma.** `σ` normalises `Π` (the lemma on the groups `Π ⊂ Π̂`, (c): `σ` commutes with `θ₁, θ₂` and preserves `Γ`). -/
theorem sigma_conj_mem {π : Equiv.Perm H} (h : π ∈ Pi) : sigma * π * sigma⁻¹ ∈ Pi := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨γ, hγ, rfl⟩ := (mem_GammaP_iff x).1 hx
      have : sigma * L γ * sigma⁻¹ = L (H.gσ γ) := by rw [sigma_L, mul_assoc, mul_inv_cancel, mul_one]
      rw [this]; exact GammaP_le_Pi (L_mem_GammaP (gσ_mem hγ))
    · rcases hx with rfl | rfl
      · rw [sigma_comm_theta1, mul_assoc, mul_inv_cancel, mul_one]; exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
      · rw [sigma_comm_theta2, mul_assoc, mul_inv_cancel, mul_one]; exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  | one => simp [Pi.one_mem]
  | mul x y _ _ hx hy =>
    have : sigma * (x * y) * sigma⁻¹ = (sigma * x * sigma⁻¹) * (sigma * y * sigma⁻¹) := by group
    rw [this]; exact mul_mem hx hy
  | inv x _ hx =>
    have : sigma * x⁻¹ * sigma⁻¹ = (sigma * x * sigma⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hx

/-- Conjugation by `σ` on `Π`. -/
def sigmaConj (π : Pi) : Pi := ⟨sigma * π.1 * sigma⁻¹, sigma_conj_mem π.2⟩

/-- `Π` inside `Π̂`. -/
def piHat (π : Pi) : Pihat := Subgroup.inclusion Pi_le_Pihat π

end EinsteinSmallDiameter.Construction.PrequantumCert
