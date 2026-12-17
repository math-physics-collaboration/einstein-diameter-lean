import EinsteinSmallDiameter.Existence.PairChartDefsAux2

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-!
# Jet formula and symbols of `𝔻̂` (helpers of `PairChartDefs.lean`)

`pc_jet0`: `dhatComp bg v f p = pcPhi (bg p) (D₁∘Dbg + E∘(Dv, Df)) (D₂∘Dbg + ∗∘Dv)` (only differentiability at `p`);
`pc_symDH_eq`, `pc_symBDH_eq`: `symDH`, `symBDH` in terms of `pcPhi`; `pc_jet`: the statement of `pcs_jet`;
`pcDH`, `pcDB`: the symbols as continuous linear maps, `pcDH_smooth_apply`, `pcDB_smooth_apply`.
-/

/-- `Z ↦ (Z₁, Z₂) ↦ pcPhi` as a continuous linear map. -/
noncomputable def pcPhiL (w : Alt 3) :
    ((E7 →L[ℝ] Alt 3) × (E7 →L[ℝ] Alt 6)) →L[ℝ] (Alt 1 × Alt 0) :=
  ((pcL1 w).comp (csymAlt3.comp (ContinuousLinearMap.fst ℝ _ _))).prod
    ((-(pcS7 w)).comp (pcAlt6.comp (ContinuousLinearMap.snd ℝ _ _)))

theorem pcPhiL_apply (w : Alt 3) (Z₁ : E7 →L[ℝ] Alt 3) (Z₂ : E7 →L[ℝ] Alt 6) :
    pcPhiL w (Z₁, Z₂) = pcPhi w Z₁ Z₂ := rfl

/-- The Jacobian pieces in the background. -/
noncomputable def pcD1 (w : Alt 3) (x : Alt 1 × Alt 0) : Alt 3 →L[ℝ] Alt 3 :=
  fderiv ℝ (fun w' => pcE1 w' x) w

noncomputable def pcD2 (w : Alt 3) (v : Alt 1) : Alt 3 →L[ℝ] Alt 6 :=
  fderiv ℝ (fun w' => pcS1 w' v) w

theorem pc_atPoint_interior (V : (x : E7) → TangentSpace 𝓘₇ x) (Θ' : TauCeti.RoughForm 𝓘₇ E7 ℝ 4)
    (y : E7) :
    atPoint (k := 3) (TauCeti.RoughForm.interior V Θ') y =
      (atPoint (k := 4) Θ' y).curryLeft (V y) := by
  ext v
  rfl

/-- The multiplier of `dhatComp` is `alt` of the derivative of `E`. -/
theorem pc_mu_eq (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0) (p : E7) :
    atPoint (k := 4) (muGen bg (fun y => pcSharp (atPoint (k := 3) bg y) (atPoint (k := 1) v y))
        (fun y => atPoint (k := 0) f y ![])) p =
      csymAlt3 (fderiv ℝ (fun y : E7 => pcE1 (atPoint (k := 3) bg y)
        (atPoint (k := 1) v y, atPoint (k := 0) f y)) p) := by
  have hfun : (fun x : E7 => atPoint (k := 3) (TauCeti.RoughForm.interior
      (fun y => pcSharp (atPoint (k := 3) bg y) (atPoint (k := 1) v y))
      (fun y => (Theta (atPoint (k := 3) bg y) : Alt 4))) x +
        (atPoint (k := 0) f x ![]) • atPoint (k := 3) bg x) =
      fun y => pcE1 (atPoint (k := 3) bg y) (atPoint (k := 1) v y, atPoint (k := 0) f y) := by
    funext y
    rw [pcE1_apply]
    congr 1
  unfold muGen
  show TauCeti.mextDeriv _ p = _
  exact (TauCeti.mextDeriv_eq_extDeriv (E := E7) (F := ℝ) (k := 3) _ p).trans
    ((congrArg (fun F : E7 → Alt 3 => extDeriv F p) hfun).trans rfl)

theorem pc_codiff_eq (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0) (p : E7) :
    (dhatComp bg v f p).2 = -(pcS7 (atPoint (k := 3) bg p)
      (pcAlt6 (fderiv ℝ (fun y : E7 => pcS1 (atPoint (k := 3) bg y) (atPoint (k := 1) v y)) p))) := by
  have hfun : (fun y : E7 => starφ (atPoint (k := 3) bg y) one_add_six (atPoint (k := 1) v y)) =
      fun y => pcS1 (atPoint (k := 3) bg y) (atPoint (k := 1) v y) :=
    funext fun y => (pcS1_apply _ _).symm
  have e : atPoint (k := 7) (TauCeti.mextDeriv
      (fun y : E7 => starφ (atPoint (k := 3) bg y) one_add_six (atPoint (k := 1) v y))) p =
      pcAlt6 (fderiv ℝ (fun y : E7 => pcS1 (atPoint (k := 3) bg y) (atPoint (k := 1) v y)) p) := by
    show TauCeti.mextDeriv _ p = _
    refine (TauCeti.mextDeriv_eq_extDeriv (E := E7) (F := ℝ) (k := 6) _ p).trans ?_
    rw [hfun]
    rfl
  apply pcA_alt0_ext
  show -(starφ (atPoint (k := 3) bg p) seven_add_zero
      (atPoint (k := 7) (TauCeti.mextDeriv (fun y : E7 => starφ (atPoint (k := 3) bg y) one_add_six
        (atPoint (k := 1) v y))) p)) ![] = _
  rw [e, pcS7_apply]
  rfl

theorem pc_dhat_fst (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0) (p : E7) :
    (dhatComp bg v f p).1 = pcL1 (atPoint (k := 3) bg p)
      (atPoint (k := 4) (muGen bg (fun y => pcSharp (atPoint (k := 3) bg y) (atPoint (k := 1) v y))
        (fun y => atPoint (k := 0) f y ![])) p) :=
  (pcL1_apply _ _).symm

/-- First-order structure at one point, only differentiability at `p` is needed. -/
theorem pc_jet0 (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0) {p : E7} (hpos : IsPositive (atPoint (k := 3) bg p))
    (hbg : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
    (hv : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 1) v q) p)
    (hf : DifferentiableAt ℝ (fun q : E7 => atPoint (k := 0) f q) p) :
    dhatComp bg v f p = pcPhi (atPoint (k := 3) bg p)
      ((pcD1 (atPoint (k := 3) bg p) (atPoint (k := 1) v p, atPoint (k := 0) f p)).comp
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) +
        (pcE1 (atPoint (k := 3) bg p)).comp
          ((fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
            (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p)))
      ((pcD2 (atPoint (k := 3) bg p) (atPoint (k := 1) v p)).comp
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) +
        (pcS1 (atPoint (k := 3) bg p)).comp (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p)) := by
  have hE : DifferentiableAt ℝ pcE1 (atPoint (k := 3) bg p) :=
    (pcE1_smooth.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ pcS1 (atPoint (k := 3) bg p) :=
    (pcS1_smooth.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos)).differentiableAt (by simp)
  have hζ : DifferentiableAt ℝ (fun q : E7 => (atPoint (k := 1) v q, atPoint (k := 0) f q)) p :=
    hv.prodMk hf
  have j1 : fderiv ℝ (fun y : E7 => pcE1 (atPoint (k := 3) bg y)
        (atPoint (k := 1) v y, atPoint (k := 0) f y)) p =
      (pcD1 (atPoint (k := 3) bg p) (atPoint (k := 1) v p, atPoint (k := 0) f p)).comp
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) +
        (pcE1 (atPoint (k := 3) bg p)).comp
          ((fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
            (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p)) := by
    ext1 h
    have := csym_fderiv_jet pcE1 (bg := fun q : E7 => atPoint (k := 3) bg q)
      (ζ := fun q : E7 => (atPoint (k := 1) v q, atPoint (k := 0) f q)) hE hbg hζ h
    rw [this, (hv.hasFDerivAt.prodMk hf.hasFDerivAt).fderiv]
    rfl
  have j2 : fderiv ℝ (fun y : E7 => pcS1 (atPoint (k := 3) bg y) (atPoint (k := 1) v y)) p =
      (pcD2 (atPoint (k := 3) bg p) (atPoint (k := 1) v p)).comp
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) +
        (pcS1 (atPoint (k := 3) bg p)).comp (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p) := by
    ext1 h
    have := csym_fderiv_jet pcS1 (bg := fun q : E7 => atPoint (k := 3) bg q)
      (ζ := fun q : E7 => atPoint (k := 1) v q) hS hbg hv h
    rw [this]
    rfl
  refine Prod.ext ?_ ?_
  · rw [pc_dhat_fst, pc_mu_eq, j1]
    rfl
  · rw [pc_codiff_eq, j2]
    rfl

theorem pc_decomp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : E7 →L[ℝ] X) :
    T = ∑ j, (E7.coord j).smulRight (T (E7.e j)) := by
  ext1 v
  conv_lhs => rw [E7.eq_sum_e v]
  simp [map_sum, map_smul]

theorem pcPhi_sum (w : Alt 3) (a : Fin 7 → (E7 →L[ℝ] Alt 3)) (b : Fin 7 → (E7 →L[ℝ] Alt 6)) :
    ∑ j, pcPhi w (a j) (b j) = pcPhi w (∑ j, a j) (∑ j, b j) := by
  have h : ∀ j, pcPhi w (a j) (b j) = pcPhiL w (a j, b j) := fun j => (pcPhiL_apply w _ _).symm
  simp_rw [h]
  rw [← pcPhiL_apply, ← map_sum]
  congr 1

theorem pc_symDH_eq {w : Alt 3} (hw : IsPositive w) (j : Fin 7) (x : Alt 1 × Alt 0) :
    symDH w j x = pcPhi w ((E7.coord j).smulRight (pcE1 w x))
      ((E7.coord j).smulRight (pcS1 w x.1)) := by
  have hdv : HasFDerivAt (fun q : E7 => (E7.coord j q) • x.1) ((E7.coord j).smulRight x.1) 0 :=
    (E7.coord j).hasFDerivAt.smul_const x.1
  have hdf : HasFDerivAt (fun q : E7 => (E7.coord j q) • x.2) ((E7.coord j).smulRight x.2) 0 :=
    (E7.coord j).hasFDerivAt.smul_const x.2
  have := pc_jet0 (fun _ => w) (fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1)
    (fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.2) (p := 0) hw
    (differentiableAt_const _) hdv.differentiableAt hdf.differentiableAt
  unfold symDH
  rw [this]
  have h1 : fderiv ℝ (fun q : E7 => atPoint (k := 3) (fun _ : E7 => w) q) 0 = 0 := by
    show fderiv ℝ (fun _ : E7 => w) 0 = 0
    simp
  have h2 : fderiv ℝ (fun q : E7 => atPoint (k := 1)
      (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1) q) 0 =
      (E7.coord j).smulRight x.1 := hdv.fderiv
  have h3 : fderiv ℝ (fun q : E7 => atPoint (k := 0)
      (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.2) q) 0 =
      (E7.coord j).smulRight x.2 := hdf.fderiv
  have h0 : atPoint (k := 3) (fun _ : E7 => w) 0 = w := rfl
  have hv0 : atPoint (k := 1) (fun p : E7 => ((show EuclideanSpace ℝ (Fin 7) from p) j) • x.1) 0 = 0 := by
    show ((show EuclideanSpace ℝ (Fin 7) from (0 : E7)) j) • x.1 = 0
    have h00 : ((show EuclideanSpace ℝ (Fin 7) from (0 : E7)) j) = 0 := rfl
    rw [h00, zero_smul]
  rw [h1, h2, h3, h0]
  congr 1
  · ext1 h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [← Prod.smul_mk, map_smul]
  · ext1 h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.smulRight_apply]
    rw [map_smul]

theorem pc_symBDH_eq {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (x : Alt 1 × Alt 0) :
    symBDH w L x = pcPhi w ((pcD1 w x).comp L) ((pcD2 w x.1).comp L) := by
  have hd : HasFDerivAt (fun q : E7 => w + L q) L 0 := by
    simpa using (L.hasFDerivAt).const_add w
  have := pc_jet0 (fun p => w + L p) (fun _ => x.1) (fun _ => x.2) (p := 0)
    (by show IsPositive (w + L 0); simpa using hw) hd.differentiableAt
    (differentiableAt_const _) (differentiableAt_const _)
  unfold symBDH
  rw [this]
  have h1 : fderiv ℝ (fun q : E7 => atPoint (k := 3) (fun p : E7 => w + L p) q) 0 = L := hd.fderiv
  have h2 : fderiv ℝ (fun q : E7 => atPoint (k := 1) (fun _ : E7 => x.1) q) 0 = 0 := by
    show fderiv ℝ (fun _ : E7 => x.1) 0 = 0
    simp
  have h3 : fderiv ℝ (fun q : E7 => atPoint (k := 0) (fun _ : E7 => x.2) q) 0 = 0 := by
    show fderiv ℝ (fun _ : E7 => x.2) 0 = 0
    simp
  have h0 : atPoint (k := 3) (fun p : E7 => w + L p) 0 = w := by
    show w + L 0 = w
    simp
  have hx : (atPoint (k := 1) (fun _ : E7 => x.1) 0, atPoint (k := 0) (fun _ : E7 => x.2) 0) = x := rfl
  have hx1 : atPoint (k := 1) (fun _ : E7 => x.1) 0 = x.1 := rfl
  rw [h1, h2, h3, h0, hx, hx1]
  congr 1
  · ext1 h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.prod_apply, Prod.mk_zero_zero, map_zero,
      add_zero]
  · ext1 h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, add_zero]

theorem pc_jet {U : Set E7} (hU : IsOpen U) (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1) (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0)
    (hbg : ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) U)
    (hpos : ∀ p ∈ U, IsPositive (atPoint (k := 3) bg p))
    (hv : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) v p) U)
    (hf : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) f p) U) {p : E7} (hp : p ∈ U) :
    dhatComp bg v f p =
      ∑ j, symDH (atPoint (k := 3) bg p) j
          (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p (EuclideanSpace.single j 1),
            fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p (EuclideanSpace.single j 1)) +
        symBDH (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
          (atPoint (k := 1) v p, atPoint (k := 0) f p) := by
  have hbgd : DifferentiableAt ℝ (fun p : E7 => atPoint (k := 3) bg p) p :=
    (hbg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
  have hvd : DifferentiableAt ℝ (fun p : E7 => atPoint (k := 1) v p) p :=
    (hv.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
  have hfd : DifferentiableAt ℝ (fun p : E7 => atPoint (k := 0) f p) p :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
  have hw := hpos p hp
  rw [pc_jet0 bg v f hw hbgd hvd hfd]
  have hsingle : ∀ j : Fin 7,
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) = E7.e j := by
    intro j
    refine (E7.ext fun i => ?_).symm
    show (if i = j then (1:ℝ) else 0) = (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin 7)) i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp only [hsingle]
  rw [pc_symBDH_eq hw]
  have hsum : ∑ j, symDH (atPoint (k := 3) bg p) j
      (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p (E7.e j),
        fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p (E7.e j)) =
      pcPhi (atPoint (k := 3) bg p)
        ((pcE1 (atPoint (k := 3) bg p)).comp
          ((fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
            (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p)))
        ((pcS1 (atPoint (k := 3) bg p)).comp (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p)) := by
    have h1 : ∀ j, symDH (atPoint (k := 3) bg p) j
        (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p (E7.e j),
          fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p (E7.e j)) =
        pcPhi (atPoint (k := 3) bg p)
          ((E7.coord j).smulRight (((pcE1 (atPoint (k := 3) bg p)).comp
            ((fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
              (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p))) (E7.e j)))
          ((E7.coord j).smulRight (((pcS1 (atPoint (k := 3) bg p)).comp
            (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p)) (E7.e j))) :=
      fun j => pc_symDH_eq hw j _
    rw [Finset.sum_congr rfl (fun j _ => h1 j), pcPhi_sum,
      ← pc_decomp ((pcE1 (atPoint (k := 3) bg p)).comp
        ((fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
          (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p))),
      ← pc_decomp ((pcS1 (atPoint (k := 3) bg p)).comp
        (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p))]
  rw [hsum, pcPhi_add, add_comm]


/-! ### The symbols as continuous linear maps -/

theorem pcSR_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : E7 →L[ℝ] ℝ) (a b : X) :
    c.smulRight (a + b) = c.smulRight a + c.smulRight b := by
  ext1 h
  simp [smul_add]

theorem pcSR_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : E7 →L[ℝ] ℝ) (r : ℝ)
    (a : X) : c.smulRight (r • a) = r • c.smulRight a := by
  ext1 h
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply]
  exact smul_comm _ _ _

/-- `x ↦ symDH w j x` as a continuous linear map (for every `w`). -/
noncomputable def pcDH (w : Alt 3) (j : Fin 7) : (Alt 1 × Alt 0) →L[ℝ] (Alt 1 × Alt 0) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pcPhi w ((E7.coord j).smulRight (pcE1 w x))
        ((E7.coord j).smulRight (pcS1 w x.1))
      map_add' := fun x y => by
        simp only [map_add, Prod.fst_add, pcSR_add, pcPhi_add]
      map_smul' := fun r x => by
        have h1 : (E7.coord j).smulRight (r • pcE1 w x) = r • (E7.coord j).smulRight (pcE1 w x) :=
          by
            ext1 h
            simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply]
            exact smul_comm _ _ _
        have h2 : (E7.coord j).smulRight (r • pcS1 w x.1) = r • (E7.coord j).smulRight (pcS1 w x.1) :=
          by
            ext1 h
            simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply]
            exact smul_comm _ _ _
        simp only [map_smul, Prod.smul_fst, RingHom.id_apply]
        rw [h1, h2, pcPhi_smul] }

theorem pcDH_apply (w : Alt 3) (j : Fin 7) (x : Alt 1 × Alt 0) :
    pcDH w j x = pcPhi w ((E7.coord j).smulRight (pcE1 w x))
        ((E7.coord j).smulRight (pcS1 w x.1)) := rfl

theorem pcAP_add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : E7 →L[ℝ] (X →L[ℝ] Y)) (x y : X) :
    (ContinuousLinearMap.apply ℝ Y (x + y)).comp A =
      (ContinuousLinearMap.apply ℝ Y x).comp A + (ContinuousLinearMap.apply ℝ Y y).comp A := by
  ext1 h
  simp

theorem pcAP_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : E7 →L[ℝ] (X →L[ℝ] Y)) (r : ℝ) (x : X) :
    (ContinuousLinearMap.apply ℝ Y (r • x)).comp A =
      r • (ContinuousLinearMap.apply ℝ Y x).comp A := by
  ext1 h
  simp

/-- `x ↦ symBDH w L x` as a continuous linear map (for every `w`, through `fderiv pcE1 w`). -/
noncomputable def pcDB (w : Alt 3) (L : E7 →L[ℝ] Alt 3) : (Alt 1 × Alt 0) →L[ℝ] (Alt 1 × Alt 0) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pcPhi w ((ContinuousLinearMap.apply ℝ (Alt 3) x).comp
          ((fderiv ℝ pcE1 w).comp L))
        ((ContinuousLinearMap.apply ℝ (Alt 6) x.1).comp ((fderiv ℝ pcS1 w).comp L))
      map_add' := fun x y => by
        simp only [pcAP_add, Prod.fst_add, pcPhi_add]
      map_smul' := fun r x => by
        simp only [pcAP_smul, Prod.smul_fst, pcPhi_smul, RingHom.id_apply] }



theorem pc_fderiv_apply {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : P → (X →L[ℝ] Y)) {w : P} (hM : DifferentiableAt ℝ M w) (x : X) :
    fderiv ℝ (fun w' => M w' x) w = (ContinuousLinearMap.apply ℝ Y x).comp (fderiv ℝ M w) :=
  ((ContinuousLinearMap.apply ℝ Y x).hasFDerivAt.comp w hM.hasFDerivAt).fderiv

theorem pcDB_eq {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (x : Alt 1 × Alt 0) :
    pcDB w L x = pcPhi w ((pcD1 w x).comp L) ((pcD2 w x.1).comp L) := by
  have hE : DifferentiableAt ℝ pcE1 w :=
    (pcE1_smooth.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ pcS1 w :=
    (pcS1_smooth.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp)
  have e1 : pcD1 w x = (ContinuousLinearMap.apply ℝ (Alt 3) x).comp (fderiv ℝ pcE1 w) :=
    pc_fderiv_apply pcE1 hE x
  have e2 : pcD2 w x.1 = (ContinuousLinearMap.apply ℝ (Alt 6) x.1).comp (fderiv ℝ pcS1 w) :=
    pc_fderiv_apply pcS1 hS x.1
  rw [e1, e2]
  rfl

set_option maxRecDepth 100000 in
theorem pcDH_smooth_apply (j : Fin 7) (x : Alt 1 × Alt 0) :
    ContDiffOn ℝ ∞ (fun w => pcDH w j x) {w : Alt 3 | IsPositive w} := by
  have hZ1 : ContDiffOn ℝ ∞ (fun w => (E7.coord j).smulRight (pcE1 w x))
      {w : Alt 3 | IsPositive w} := by
    rw [contDiffOn_clm_apply]
    intro h
    exact (pcE1_smooth_apply x).const_smul (E7.coord j h)
  have hZ2 : ContDiffOn ℝ ∞ (fun w => (E7.coord j).smulRight (pcS1 w x.1))
      {w : Alt 3 | IsPositive w} := by
    rw [contDiffOn_clm_apply]
    intro h
    exact (pcS1_smooth.clm_apply contDiffOn_const).const_smul (E7.coord j h)
  exact pcPhi_smooth contDiffOn_id hZ1 hZ2 (fun w hw => hw)

set_option maxRecDepth 100000 in
theorem pcDB_smooth_apply (x : Alt 1 × Alt 0) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => pcDB q.1 q.2 x)
      ({w : Alt 3 | IsPositive w} ×ˢ Set.univ) := by
  set s : Set (Alt 3 × (E7 →L[ℝ] Alt 3)) := {w : Alt 3 | IsPositive w} ×ˢ Set.univ with hs
  have hmaps : Set.MapsTo (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => q.1) s {w : Alt 3 | IsPositive w} :=
    fun q hq => hq.1
  have hfst : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => q.1) s := contDiffOn_fst
  have hsnd : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => q.2) s := contDiffOn_snd
  have hG1 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun w' => pcE1 w' x) w) {w : Alt 3 | IsPositive w} :=
    (pcE1_smooth_apply x).fderiv_of_isOpen isOpen_setOf_isPositive (by simp)
  have hg2 : ContDiffOn ℝ ∞ (fun w' => pcS1 w' x.1) {w : Alt 3 | IsPositive w} :=
    pcS1_smooth.clm_apply contDiffOn_const
  have hG2 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun w' => pcS1 w' x.1) w) {w : Alt 3 | IsPositive w} :=
    hg2.fderiv_of_isOpen isOpen_setOf_isPositive (by simp)
  have hZ1 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      (fderiv ℝ (fun w' => pcE1 w' x) q.1).comp q.2) s :=
    (hG1.comp hfst hmaps).clm_comp hsnd
  have hZ2 : ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) =>
      (fderiv ℝ (fun w' => pcS1 w' x.1) q.1).comp q.2) s :=
    (hG2.comp hfst hmaps).clm_comp hsnd
  exact (pcPhi_smooth hfst hZ1 hZ2 (fun q hq => hq.1)).congr fun q hq => pcDB_eq hq.1 q.2 x

end Existence
end EinsteinSmallDiameter
