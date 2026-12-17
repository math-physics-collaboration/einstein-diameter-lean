import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB4

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 5

`det_X012` (`det_U(X₀,X₁,X₂,ιy) = det_F(y)`), increasing listings `lst0` of `{0,1,2} ∪ (3+σ)` and the
pointwise formula `bot_pt` for the pure-`Y` part of `∗_Nθ` (lemma `slice_starN_bot`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxB
open Construction CoreProduct CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- The coordinate `c_j` as a linear map. -/
noncomputable def adaptedCoordsL (p : E3 × Y.ah.Y) (j : Fin 7) : E7 →ₗ[ℝ] ℝ where
  toFun := adaptedCoords Y p j
  map_add' := adaptedCoords_add Y p j
  map_smul' := fun r u => by simpa using adaptedCoords_smul Y p j r u

theorem Ub_repr_eq (p : E3 × Y.ah.Y) (c : Fin 7) (v : E7) :
    (Ub Y p).repr v c = adaptedCoords Y p c v := by
  have h : (Ub Y p).coord c = adaptedCoordsL Y p c := by
    refine Module.Basis.ext (Ub Y p) fun d => ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Ub_apply]
    show _ = adaptedCoords Y p c (Ucon Y p d)
    rw [coords_Ucon, Finsupp.single_apply]
    by_cases hcd : c = d
    · simp [hcd]
    · simp [hcd, Ne.symm hcd]
  have := congrArg (fun f => f v) h
  simpa [Module.Basis.coord_apply, adaptedCoordsL] using this

theorem det_eq_zero_of_coord (p : E3 × Y.ah.Y) (v : Fin 7 → E7) (c : Fin 7)
    (h : ∀ j, adaptedCoords Y p c (v j) = 0) : (Ub Y p).det v = 0 := by
  rw [Module.Basis.det_apply]
  refine Matrix.det_eq_zero_of_row_eq_zero c fun j => ?_
  rw [Module.Basis.toMatrix_apply, Ub_repr_eq]
  exact h j

/-- `incYL` as a linear map on the tangent space. -/
noncomputable def incYLt (p : E3 × Y.ah.Y) : TangentSpace 𝓘₄ p.2 →ₗ[ℝ] E7 where
  toFun v := incYL v
  map_add' a b := incYL.map_add a b
  map_smul' r a := incYL.map_smul r a

/-- The alternating map `y ↦ det_U(X₀, X₁, X₂, ιy)` on `T_yY`. -/
noncomputable def detX012 (p : E3 × Y.ah.Y) : TangentSpace 𝓘₄ p.2 [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  ((((Ub Y p).det.curryLeft (Xv 0)).curryLeft (Xv 1)).curryLeft (Xv 2)).compLinearMap
    (incYLt Y p)

theorem detX012_apply (p : E3 × Y.ah.Y) (z : Fin 4 → TangentSpace 𝓘₄ p.2) :
    detX012 Y p z = (Ub Y p).det (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun j => incYL (z j)))) : Fin 7 → E7) := by
  unfold detX012
  rw [AlternatingMap.compLinearMap_apply]
  rw [AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_apply_apply,
    AlternatingMap.curryLeft_apply_apply]
  rfl

/-- `det_U(X₀, X₁, X₂, ιy₁, …, ιy₄) = det_F(y₁, …, y₄)`. -/
theorem det_X012 (p : E3 × Y.ah.Y) (y : Fin 4 → TangentSpace 𝓘₄ p.2) :
    (Ub Y p).det (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2) (fun j => incYL (y j)))) :
      Fin 7 → E7) = (adaptedBasis Y p.2).toBasis.det y := by
  set F := adaptedBasis Y p.2 with hF
  have h := AlternatingMap.eq_smul_basis_det F.toBasis (detX012 Y p)
  have h2 := congrArg (fun f => f y) h
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
  have e2 : (Ub Y p).det (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun j => incYL (F.toBasis j)))) : Fin 7 → E7) = 1 := by
    have : (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun j => incYL (F.toBasis j)))) : Fin 7 → E7) = (Ub Y p : Fin 7 → E7) := by
      funext i
      fin_cases i <;> simp [Ub_apply, Ucon, hF] <;> rfl
    rw [this, Module.Basis.det_self]
  rw [← detX012_apply, h2, show detX012 Y p F.toBasis = 1 from (detX012_apply Y p _).trans e2]
  ring

/-- strict monotonicity of `Fin.cons` -/
theorem strictMono_cons7 {n : ℕ} {a : Fin 7} {f : Fin n → Fin 7} (hf : StrictMono f)
    (h : ∀ j, a < f j) : StrictMono (Fin.cons a f : Fin (n + 1) → Fin 7) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => simpa using h j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (by simp)
    | succ j => simpa using hf (Fin.succ_lt_succ_iff.mp hij)

/-- the increasing listing of `{0,1,2} ∪ (3 + σ)` -/
def lst0 {q : ℕ} (σ : Fin q → Fin 4) : Fin (q + 1 + 1 + 1) → Fin 7 :=
  Fin.cons (0 : Fin 7) (Fin.cons (1 : Fin 7) (Fin.cons (2 : Fin 7)
    (fun j => (⟨3 + (σ j : ℕ), by have := (σ j).2; omega⟩ : Fin 7))))

theorem lst0_strictMono {q : ℕ} {σ : Fin q → Fin 4} (hσ : StrictMono σ) : StrictMono (lst0 σ) := by
  have h3 : StrictMono (fun j => (⟨3 + (σ j : ℕ), by have := (σ j).2; omega⟩ : Fin 7)) := by
    intro i j hij
    have := hσ hij
    simp only [Fin.mk_lt_mk]
    exact Nat.add_lt_add_left this 3
  refine strictMono_cons7 (strictMono_cons7 (strictMono_cons7 h3 ?_) ?_) ?_
  · intro j
    rw [Fin.lt_def]
    show (2 : ℕ) < 3 + (σ j : ℕ)
    omega
  · intro j
    induction j using Fin.cases with
    | zero => rw [Fin.lt_def]; show (1 : ℕ) < 2; omega
    | succ j =>
      rw [Fin.lt_def]
      show (1 : ℕ) < 3 + (σ j : ℕ)
      omega
  · intro j
    induction j using Fin.cases with
    | zero => rw [Fin.lt_def]; show (0 : ℕ) < 1; omega
    | succ j =>
      induction j using Fin.cases with
      | zero => rw [Fin.lt_def]; show (0 : ℕ) < 2; omega
      | succ j =>
        rw [Fin.lt_def]
        show (0 : ℕ) < 3 + (σ j : ℕ)
        omega

theorem lst0_injective {q : ℕ} {σ σ' : Fin q → Fin 4} (h : lst0 σ = lst0 σ') : σ = σ' := by
  funext j
  have := congrFun h j.succ.succ.succ
  simp only [lst0, Fin.cons_succ, Fin.mk.injEq] at this
  exact Fin.ext (by omega)

theorem Ucon_lst0 (p : E3 × Y.ah.Y) {q : ℕ} (σ : Fin q → Fin 4) :
    Ucon Y p ∘ lst0 σ = Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2)
      (fun j => incYL (adaptedBasis Y p.2 (σ j))))) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [lst0, Ucon]
  | succ i =>
    induction i using Fin.cases with
    | zero => simp [lst0, Ucon]; try rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [lst0, Ucon]; try rfl
      | succ j => simp [lst0, Ucon]

theorem recover0 {q : ℕ} {L : Fin (q + 1 + 1 + 1) → Fin 7} (hL : StrictMono L)
    (h0 : ∃ i, L i = 0) (h1 : ∃ i, L i = 1) (h2 : ∃ i, L i = 2) :
    ∃ σ : Fin q → Fin 4, StrictMono σ ∧ L = lst0 σ := by
  have hv : ∀ a b : Fin (q + 1 + 1 + 1), (a : ℕ) < b → (L a : ℕ) < L b :=
    fun a b h => Fin.lt_def.mp (hL (Fin.lt_def.mpr h))
  obtain ⟨i0, hi0⟩ := h0
  obtain ⟨i1, hi1⟩ := h1
  obtain ⟨i2, hi2⟩ := h2
  have e0 : (L i0 : ℕ) = 0 := by rw [hi0]; rfl
  have e1 : (L i1 : ℕ) = 1 := by rw [hi1]; rfl
  have e2 : (L i2 : ℕ) = 2 := by rw [hi2]; rfl
  set a0 : Fin (q + 1 + 1 + 1) := 0 with ha0
  set a1 : Fin (q + 1 + 1 + 1) := (0 : Fin (q + 1 + 1)).succ with ha1
  set a2 : Fin (q + 1 + 1 + 1) := (0 : Fin (q + 1)).succ.succ with ha2
  have va0 : (a0 : ℕ) = 0 := rfl
  have va1 : (a1 : ℕ) = 1 := rfl
  have va2 : (a2 : ℕ) = 2 := rfl
  -- L a0 = 0, L a1 = 1, L a2 = 2
  have l0 : (L a0 : ℕ) = 0 := by
    by_cases h : (i0 : ℕ) = 0
    · have : i0 = a0 := Fin.ext (by omega)
      rw [← this]; exact e0
    · have := hv a0 i0 (by omega); omega
  have l1 : (L a1 : ℕ) = 1 := by
    have g1 := hv a0 a1 (by omega)
    by_cases h : (i1 : ℕ) = 1
    · have : i1 = a1 := Fin.ext (by omega)
      rw [← this]; exact e1
    · by_cases h' : (i1 : ℕ) = 0
      · have : i1 = a0 := Fin.ext (by omega)
        rw [this] at e1; omega
      · have := hv a1 i1 (by omega); omega
  have l2 : (L a2 : ℕ) = 2 := by
    have g1 := hv a1 a2 (by omega)
    by_cases h : (i2 : ℕ) = 2
    · have : i2 = a2 := Fin.ext (by omega)
      rw [← this]; exact e2
    · by_cases h' : (i2 : ℕ) = 0
      · have : i2 = a0 := Fin.ext (by omega)
        rw [this] at e2; omega
      · by_cases h'' : (i2 : ℕ) = 1
        · have : i2 = a1 := Fin.ext (by omega)
          rw [this] at e2; omega
        · have := hv a2 i2 (by omega); omega
  have hge : ∀ j : Fin q, 3 ≤ (L j.succ.succ.succ : ℕ) := by
    intro j
    have := hv a2 j.succ.succ.succ (by simp [va2])
    omega
  have hlt : ∀ j : Fin q, (L j.succ.succ.succ : ℕ) < 7 := fun j => (L _).2
  refine ⟨fun j => ⟨(L j.succ.succ.succ : ℕ) - 3, by have := hge j; have := hlt j; omega⟩, ?_, ?_⟩
  · intro i j hij
    have := hv i.succ.succ.succ j.succ.succ.succ (by simpa using hij)
    have := hge i
    simp only [Fin.mk_lt_mk]
    omega
  · funext i
    induction i using Fin.cases with
    | zero => exact Fin.ext (by simpa [lst0] using l0)
    | succ i =>
      induction i using Fin.cases with
      | zero => exact Fin.ext (l1.trans rfl)
      | succ i =>
        induction i using Fin.cases with
        | zero => exact Fin.ext (l2.trans rfl)
        | succ j =>
          have := hge j
          simp only [lst0, Fin.cons_succ]
          exact Fin.ext (by simp; omega)

theorem tup3 {M : Type*} (q l : ℕ) (hY : q + l = 4) (h7 : 7 = q + 1 + 1 + 1 + l) (x0 x1 x2 : M)
    (g : Fin q → M) (w : Fin l → M) :
    (Fin.append (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 g)) : Fin (q + 1 + 1 + 1) → M) w ∘
        Fin.cast h7 : Fin 7 → M) =
      Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.append g w ∘ Fin.cast hY.symm))) := by
  have hq : q ≤ 4 := by omega
  obtain rfl : l = 4 - q := by omega
  interval_cases q <;> (funext i; fin_cases i <;> rfl)

theorem coord_append_zero (p : E3 × Y.ah.Y) (c : Fin 7) (hc : (c : ℕ) < 3) {k l : ℕ}
    (L : Fin k → Fin 7) (hL : ∀ i, L i ≠ c) (u : Fin l → TangentSpace 𝓘₄ p.2)
    (j : Fin (k + l)) :
    adaptedCoords Y p c (Fin.append (Ucon Y p ∘ L) (fun i => incYL (u i)) j) = 0 := by
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Function.comp_apply, coords_Ucon, if_neg (Ne.symm (hL i))]
  | right i =>
    rw [Fin.append_right, adaptedCoords_incYL, dif_pos hc]

theorem det_zero_of_missing (p : E3 × Y.ah.Y) (c : Fin 7) (hc : (c : ℕ) < 3) {k l : ℕ}
    (h7 : 7 = k + l) (L : Fin k → Fin 7) (hL : ∀ i, L i ≠ c) (u : Fin l → TangentSpace 𝓘₄ p.2) :
    (Ub Y p).det (Fin.append (Ucon Y p ∘ L) (fun i => incYL (u i)) ∘ Fin.cast h7) = 0 :=
  det_eq_zero_of_coord Y p _ c fun m => coord_append_zero Y p c hc L hL u _

theorem det_zero_of_dup (p : E3 × Y.ah.Y) {k l : ℕ}
    (h7 : 7 = k + l) (L : Fin k → Fin 7) (w : Fin l → E7) (a : Fin k) (b : Fin l)
    (hab : Ucon Y p (L a) = w b) :
    (Ub Y p).det (Fin.append (Ucon Y p ∘ L) w ∘ Fin.cast h7) = 0 := by
  refine AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.cast h7.symm (Fin.castAdd l a))
    (j := Fin.cast h7.symm (Fin.natAdd k b)) ?_ ?_
  · simp [Fin.append_left, Fin.append_right, hab]
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

/-- The subset `{0,1,2} ∪ (3 + t)` of `Fin 7`. -/
noncomputable def phi0 {q : ℕ} (t : Set.powersetCard (Fin 4) q) :
    Set.powersetCard (Fin 7) (q + 1 + 1 + 1) :=
  Set.powersetCard.ofFinEmbEquiv
    (OrderEmbedding.ofStrictMono (lst0 (⇑(Set.powersetCard.ofFinEmbEquiv.symm t)))
      (lst0_strictMono (Set.powersetCard.ofFinEmbEquiv.symm t).strictMono))

theorem phi0_symm {q : ℕ} (t : Set.powersetCard (Fin 4) q) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (phi0 t)) = lst0 (⇑(Set.powersetCard.ofFinEmbEquiv.symm t)) := by
  unfold phi0
  rw [Equiv.symm_apply_apply]
  rfl

theorem phi0_injective {q : ℕ} : Function.Injective (phi0 (q := q)) := by
  intro t t' h
  have h1 := congrArg (fun s => ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) h
  simp only [phi0_symm] at h1
  have := lst0_injective h1
  exact Set.powersetCard.ofFinEmbEquiv.symm.injective (DFunLike.coe_injective this)

theorem bot_pt (p : E3 × Y.ah.Y) {q l : ℕ} (hkl : q + 1 + 1 + 1 + l = Module.finrank ℝ E7)
    (hY : q + l = 4) (θ : Alt (q + 1 + 1 + 1)) (u : Fin l → TangentSpace 𝓘₄ p.2) :
    starφ (phiN Y p) hkl θ (fun i => incYL (u i)) =
      -∑ t : Set.powersetCard (Fin 4) q,
        θ (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2) (fun j => incYL (adaptedBasis Y p.2
            (Set.powersetCard.ofFinEmbEquiv.symm t j)))))) *
          (adaptedBasis Y p.2).toBasis.det
            (Fin.append (adaptedBasis Y p.2 ∘ Set.powersetCard.ofFinEmbEquiv.symm t) u ∘
              Fin.cast hY.symm) := by
  rw [starφ_eval]
  congr 1
  symm
  refine Finset.sum_of_injOn (fun t => phi0 t) (fun a _ b _ h => phi0_injective h)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro s _ hs
    by_contra hne
    set L := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) with hLdef
    have hdet : (Ub Y p).det (Fin.append (Ucon Y p ∘ L) (fun i => incYL (u i)) ∘
        Fin.cast (hkl.trans G2.finrank_E7.out).symm) ≠ 0 := by
      intro h0; apply hne; rw [h0, mul_zero]
    have hL : StrictMono L := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
    have hmiss : ∀ c : Fin 7, (c : ℕ) < 3 → ∃ i, L i = c := by
      intro c hc
      by_contra hno
      push_neg at hno
      exact hdet (det_zero_of_missing Y p c hc _ L hno u)
    obtain ⟨σ, hσ, hLσ⟩ := recover0 hL (hmiss 0 (by simp)) (hmiss 1 (by simp)) (hmiss 2 (by simp))
    apply hs
    refine ⟨Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono σ hσ), Finset.mem_univ _, ?_⟩
    apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    apply DFunLike.coe_injective
    rw [phi0_symm, Equiv.symm_apply_apply]
    rw [← hLdef, hLσ]
    rfl
  · intro t _
    rw [phi0_symm, Ucon_lst0]
    rw [tup3 q l hY _ (Xv 0) (Xv 1) (Xv 2)
      (fun j => incYL (adaptedBasis Y p.2 (⇑(Set.powersetCard.ofFinEmbEquiv.symm t) j)))
      (fun i => incYL (u i))]
    have e : (Fin.append (fun j => incYL (adaptedBasis Y p.2 (⇑(Set.powersetCard.ofFinEmbEquiv.symm t) j)))
        (fun i => incYL (u i)) ∘ Fin.cast hY.symm : Fin 4 → E7) =
        fun j => incYL ((Fin.append (⇑(adaptedBasis Y p.2) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm t)) u ∘
          Fin.cast hY.symm) j) := by
      funext j
      simp only [Function.comp_apply]
      generalize Fin.cast hY.symm j = m
      induction m using Fin.addCases with
      | left i => simp [Fin.append_left]
      | right i => simp [Fin.append_right]
    rw [e, det_X012]


end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
