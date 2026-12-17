import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB6

/-!
# Helpers for `CoreHodgeN.lean`, second group, part 7

Pointwise algebra of the lemma `slice_starN_pair`: `pairperm` (moving a pair of vectors in an alternating
determinant, sign `+1`), `det_X_rot`, `recover1`, `pair_pt`, `pair_form`.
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

theorem pairperm {M : Type*} [AddCommGroup M] [Module ℝ M] (D : M [⋀^Fin 7]→ₗ[ℝ] ℝ) (q l : ℕ)
    (hY : q + l = 4) (h7 : 7 = q + 1 + (l + 1 + 1)) (x0 x1 x2 : M) (g : Fin q → M) (w : Fin l → M) :
    D (Fin.append (Fin.cons x0 g : Fin (q + 1) → M) (Fin.cons x1 (Fin.cons x2 w)) ∘ Fin.cast h7) =
      D (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.append g w ∘ Fin.cast hY.symm)))) := by
  have hq : q ≤ 4 := by omega
  obtain rfl : l = 4 - q := by omega
  interval_cases q
  · congr 1
    funext i
    fin_cases i <;> rfl
  · let pp : Equiv.Perm (Fin 7) := ⟨![0, 3, 1, 2, 4, 5, 6], ![0, 2, 3, 1, 4, 5, 6], by decide, by decide⟩
    have hs : Equiv.Perm.sign pp = 1 := by decide
    have := D.map_perm (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.append g w ∘ Fin.cast hY.symm))) : Fin 7 → M) pp
    rw [hs, one_smul] at this
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
  · let pp : Equiv.Perm (Fin 7) := ⟨![0, 3, 4, 1, 2, 5, 6], ![0, 3, 4, 1, 2, 5, 6], by decide, by decide⟩
    have hs : Equiv.Perm.sign pp = 1 := by decide
    have := D.map_perm (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.append g w ∘ Fin.cast hY.symm))) : Fin 7 → M) pp
    rw [hs, one_smul] at this
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
  · let pp : Equiv.Perm (Fin 7) := ⟨![0, 3, 4, 5, 1, 2, 6], ![0, 4, 5, 1, 2, 3, 6], by decide, by decide⟩
    have hs : Equiv.Perm.sign pp = 1 := by decide
    have := D.map_perm (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.append g w ∘ Fin.cast hY.symm))) : Fin 7 → M) pp
    rw [hs, one_smul] at this
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
  · let pp : Equiv.Perm (Fin 7) := ⟨![0, 3, 4, 5, 6, 1, 2], ![0, 5, 6, 1, 2, 3, 4], by decide, by decide⟩
    have hs : Equiv.Perm.sign pp = 1 := by decide
    have := D.map_perm (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.append g w ∘ Fin.cast hY.symm))) : Fin 7 → M) pp
    rw [hs, one_smul] at this
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
/-- the increasing listing of `{i} ∪ (3 + σ)` (`i < 3`) -/
def lst1 (i : Fin 3) {q : ℕ} (σ : Fin q → Fin 4) : Fin (q + 1) → Fin 7 :=
  Fin.cons (⟨i, by have := i.2; omega⟩ : Fin 7)
    (fun j => (⟨3 + (σ j : ℕ), by have := (σ j).2; omega⟩ : Fin 7))

theorem lst1_strictMono (i : Fin 3) {q : ℕ} {σ : Fin q → Fin 4} (hσ : StrictMono σ) :
    StrictMono (lst1 i σ) := by
  have h3 : StrictMono (fun j => (⟨3 + (σ j : ℕ), by have := (σ j).2; omega⟩ : Fin 7)) := by
    intro a b hab
    have := hσ hab
    simp only [Fin.mk_lt_mk]
    exact Nat.add_lt_add_left this 3
  refine strictMono_cons7 h3 ?_
  intro j
  rw [Fin.lt_def]
  show (i : ℕ) < 3 + (σ j : ℕ)
  have := i.2
  omega

theorem lst1_injective (i : Fin 3) {q : ℕ} {σ σ' : Fin q → Fin 4} (h : lst1 i σ = lst1 i σ') :
    σ = σ' := by
  funext j
  have := congrFun h j.succ
  simp only [lst1, Fin.cons_succ, Fin.mk.injEq] at this
  exact Fin.ext (by omega)

theorem Ucon_lst1 (p : E3 × Y.ah.Y) (i : Fin 3) {q : ℕ} (σ : Fin q → Fin 4) :
    Ucon Y p ∘ lst1 i σ = Fin.cons (Xv i) (fun j => incYL (adaptedBasis Y p.2 (σ j))) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [lst1, Ucon]
  | succ j => simp [lst1, Ucon]

theorem recover1 (i : Fin 3) (i1 i2 : ℕ) (hi1 : i1 < 3) (hi2 : i2 < 3) (h12 : (i : ℕ) ≠ i1)
    (h13 : (i : ℕ) ≠ i2) (h23 : i1 ≠ i2) {q : ℕ} {L : Fin (q + 1) → Fin 7} (hL : StrictMono L)
    (hex : ∃ k, (L k : ℕ) = (i : ℕ)) (hn1 : ∀ k, (L k : ℕ) ≠ i1) (hn2 : ∀ k, (L k : ℕ) ≠ i2) :
    ∃ σ : Fin q → Fin 4, StrictMono σ ∧ L = lst1 i σ := by
  have hv : ∀ a b : Fin (q + 1), (a : ℕ) < b → (L a : ℕ) < L b :=
    fun a b h => Fin.lt_def.mp (hL (Fin.lt_def.mpr h))
  obtain ⟨k0, hk0⟩ := hex
  have hL0 : (L 0 : ℕ) = (i : ℕ) := by
    by_cases h : (k0 : ℕ) = 0
    · have : k0 = 0 := Fin.ext (by simpa using h)
      rw [← this]; exact hk0
    · have hi3 := i.2
      have := hv 0 k0 (by have e0 : ((0 : Fin (q + 1)) : ℕ) = 0 := rfl; omega)
      have a1 := hn1 0
      have a2 := hn2 0
      have := (L 0).2
      omega
  have hge : ∀ j : Fin q, 3 ≤ (L j.succ : ℕ) := by
    intro j
    have hi3 := i.2
    have := hv 0 j.succ (by simp)
    have a1 := hn1 j.succ
    have a2 := hn2 j.succ
    omega
  have hlt : ∀ j : Fin q, (L j.succ : ℕ) < 7 := fun j => (L _).2
  refine ⟨fun j => ⟨(L j.succ : ℕ) - 3, by have := hge j; have := hlt j; omega⟩, ?_, ?_⟩
  · intro a b hab
    have := hv a.succ b.succ (by simpa using hab)
    have := hge a
    simp only [Fin.mk_lt_mk]
    omega
  · funext k
    induction k using Fin.cases with
    | zero => exact Fin.ext (by simpa [lst1] using hL0)
    | succ j =>
      have := hge j
      simp only [lst1, Fin.cons_succ]
      exact Fin.ext (by simp; omega)

theorem coord_append_zero' (p : E3 × Y.ah.Y) (c : Fin 7) {k l : ℕ}
    (L : Fin k → Fin 7) (hL : ∀ i, L i ≠ c) (w : Fin l → E7)
    (hw : ∀ b, adaptedCoords Y p c (w b) = 0) (j : Fin (k + l)) :
    adaptedCoords Y p c (Fin.append (Ucon Y p ∘ L) w j) = 0 := by
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Function.comp_apply, coords_Ucon, if_neg (Ne.symm (hL i))]
  | right i =>
    rw [Fin.append_right]; exact hw i

theorem det_zero_of_missing' (p : E3 × Y.ah.Y) (c : Fin 7) {k l : ℕ}
    (h7 : 7 = k + l) (L : Fin k → Fin 7) (hL : ∀ i, L i ≠ c) (w : Fin l → E7)
    (hw : ∀ b, adaptedCoords Y p c (w b) = 0) :
    (Ub Y p).det (Fin.append (Ucon Y p ∘ L) w ∘ Fin.cast h7) = 0 :=
  det_eq_zero_of_coord Y p _ c fun m => coord_append_zero' Y p c L hL w hw _

theorem det_X_rot (p : E3 × Y.ah.Y) (i : Fin 3) (g : Fin 4 → E7) :
    (Ub Y p).det (Fin.cons (Xv i) (Fin.cons (Xv (i + 1)) (Fin.cons (Xv (i + 2)) g)) : Fin 7 → E7) =
      (Ub Y p).det (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2) g)) : Fin 7 → E7) := by
  fin_cases i
  · rfl
  · let pp : Equiv.Perm (Fin 7) := ⟨![1, 2, 0, 3, 4, 5, 6], ![2, 0, 1, 3, 4, 5, 6], by decide, by decide⟩
    have hs : Equiv.Perm.sign pp = 1 := by decide
    have := (Ub Y p).det.map_perm (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2) g)) : Fin 7 → E7) pp
    rw [hs, one_smul] at this
    rw [← this]
    congr 1
    funext k
    fin_cases k <;> rfl
  · let pp : Equiv.Perm (Fin 7) := ⟨![2, 0, 1, 3, 4, 5, 6], ![1, 2, 0, 3, 4, 5, 6], by decide, by decide⟩
    have hs : Equiv.Perm.sign pp = 1 := by decide
    have := (Ub Y p).det.map_perm (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2) g)) : Fin 7 → E7) pp
    rw [hs, one_smul] at this
    rw [← this]
    congr 1
    funext k
    fin_cases k <;> rfl

noncomputable def phi1 (i : Fin 3) {q : ℕ} (t : Set.powersetCard (Fin 4) q) :
    Set.powersetCard (Fin 7) (q + 1) :=
  Set.powersetCard.ofFinEmbEquiv
    (OrderEmbedding.ofStrictMono (lst1 i (⇑(Set.powersetCard.ofFinEmbEquiv.symm t)))
      (lst1_strictMono i (Set.powersetCard.ofFinEmbEquiv.symm t).strictMono))

theorem phi1_symm (i : Fin 3) {q : ℕ} (t : Set.powersetCard (Fin 4) q) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (phi1 i t)) =
      lst1 i (⇑(Set.powersetCard.ofFinEmbEquiv.symm t)) := by
  unfold phi1
  rw [Equiv.symm_apply_apply]
  rfl

theorem phi1_injective (i : Fin 3) {q : ℕ} : Function.Injective (phi1 i (q := q)) := by
  intro t t' h
  have h1 := congrArg (fun s => ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) h
  simp only [phi1_symm] at h1
  have := lst1_injective i h1
  exact Set.powersetCard.ofFinEmbEquiv.symm.injective (DFunLike.coe_injective this)

theorem fin3_facts (i : Fin 3) :
    (i : ℕ) ≠ ((i + 1 : Fin 3) : ℕ) ∧ (i : ℕ) ≠ ((i + 2 : Fin 3) : ℕ) ∧
      ((i + 1 : Fin 3) : ℕ) ≠ ((i + 2 : Fin 3) : ℕ) := by
  fin_cases i <;> decide

theorem pair_pt (p : E3 × Y.ah.Y) (i : Fin 3) {q l : ℕ}
    (hkl : q + 1 + (l + 1 + 1) = Module.finrank ℝ E7) (hY : q + l = 4) (ζ0 : Alt (q + 1))
    (u : Fin l → TangentSpace 𝓘₄ p.2) :
    starφ (phiN Y p) hkl ζ0 (Fin.cons (Xv (i + 1)) (Fin.cons (Xv (i + 2)) (fun j => incYL (u j)))) =
      -∑ t : Set.powersetCard (Fin 4) q,
        ζ0 (Fin.cons (Xv i) (fun j => incYL (adaptedBasis Y p.2
            (Set.powersetCard.ofFinEmbEquiv.symm t j)))) *
          (adaptedBasis Y p.2).toBasis.det
            (Fin.append (adaptedBasis Y p.2 ∘ Set.powersetCard.ofFinEmbEquiv.symm t) u ∘
              Fin.cast hY.symm) := by
  rw [starφ_eval]
  congr 1
  symm
  obtain ⟨f1, f2, f3⟩ := fin3_facts i
  refine Finset.sum_of_injOn (fun t => phi1 i t) (fun a _ b _ h => phi1_injective i h)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro s _ hs
    by_contra hne
    set L := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) with hLdef
    set w : Fin (l + 1 + 1) → E7 :=
      Fin.cons (Xv (i + 1)) (Fin.cons (Xv (i + 2)) (fun j => incYL (u j))) with hw
    have h7 := (hkl.trans G2.finrank_E7.out).symm
    have hdet : (Ub Y p).det (Fin.append (Ucon Y p ∘ L) w ∘ Fin.cast h7) ≠ 0 := by
      intro h0; apply hne; rw [h0, mul_zero]
    have hL : StrictMono L := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono
    have hex : ∃ k, (L k : ℕ) = (i : ℕ) := by
      by_contra hno
      push_neg at hno
      refine hdet (det_zero_of_missing' Y p ⟨i, by have := i.2; omega⟩ h7 L
        (fun k hk => hno k (by rw [hk])) w ?_)
      intro b
      induction b using Fin.cases with
      | zero =>
        simp only [hw, Fin.cons_zero]
        rw [CoreHodgeNAuxA3.chna_adaptedCoords_Xv, if_neg]
        exact f1
      | succ b =>
        induction b using Fin.cases with
        | zero =>
          simp only [hw, Fin.cons_succ, Fin.cons_zero]
          rw [CoreHodgeNAuxA3.chna_adaptedCoords_Xv, if_neg]
          exact f2
        | succ b =>
          simp only [hw, Fin.cons_succ]
          rw [adaptedCoords_incYL, dif_pos (by have := i.2; omega)]
    have hn1 : ∀ k, (L k : ℕ) ≠ ((i + 1 : Fin 3) : ℕ) := by
      intro k hk
      refine hdet (det_zero_of_dup Y p h7 L w k 0 ?_)
      have : L k = ⟨((i + 1 : Fin 3) : ℕ), by omega⟩ := Fin.ext hk
      rw [this]
      simp only [Ucon, hw, Fin.cons_zero]
      rw [dif_pos (Fin.is_lt _)]
    have hn2 : ∀ k, (L k : ℕ) ≠ ((i + 2 : Fin 3) : ℕ) := by
      intro k hk
      refine hdet (det_zero_of_dup Y p h7 L w k 1 ?_)
      have : L k = ⟨((i + 2 : Fin 3) : ℕ), by omega⟩ := Fin.ext hk
      rw [this]
      simp only [Ucon, hw]
      rw [dif_pos (Fin.is_lt _)]
      rfl
    obtain ⟨σ, hσ, hLσ⟩ := recover1 i _ _ (Fin.is_lt _) (Fin.is_lt _) f1 f2 f3 hL hex hn1 hn2
    apply hs
    refine ⟨Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono σ hσ), Finset.mem_univ _, ?_⟩
    apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    apply DFunLike.coe_injective
    rw [phi1_symm, Equiv.symm_apply_apply]
    rw [← hLdef, hLσ]
    rfl
  · intro t _
    rw [phi1_symm, Ucon_lst1]
    rw [pairperm (Ub Y p).det q l hY _ (Xv i) (Xv (i + 1)) (Xv (i + 2))
      (fun j => incYL (adaptedBasis Y p.2 (⇑(Set.powersetCard.ofFinEmbEquiv.symm t) j)))
      (fun j => incYL (u j))]
    have e : (Fin.append (fun j => incYL (adaptedBasis Y p.2 (⇑(Set.powersetCard.ofFinEmbEquiv.symm t) j)))
        (fun j => incYL (u j)) ∘ Fin.cast hY.symm : Fin 4 → E7) =
        fun j => incYL ((Fin.append (⇑(adaptedBasis Y p.2) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm t)) u ∘
          Fin.cast hY.symm) j) := by
      funext j
      simp only [Function.comp_apply]
      generalize Fin.cast hY.symm j = m
      induction m using Fin.addCases with
      | left i => simp [Fin.append_left]
      | right i => simp [Fin.append_right]
    rw [e, det_X_rot, det_X012]

/-- Lemma `slice_starN_pair`, with `starN` unfolded. -/
theorem pair_form {q l : ℕ} (hkl : q + 1 + (l + 1 + 1) = Module.finrank ℝ E7)
    (hY : q + l = 4) (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (q + 1)) (i : Fin 3) (x : E3) :
    sliceY Y (contractX Y (i + 2) (contractX Y (i + 1)
      (fun p => starφ (phiN Y p) hkl (atPoint ζ p)))) x =
      TauCeti.RoughForm.hodgeStar Y.ah.orientation hY (sliceY Y (contractX Y i ζ) x) := by
  funext y
  ext u
  rw [hodgeStar_Y_eval]
  have e1 : sliceY Y (contractX Y (i + 2) (contractX Y (i + 1)
      (fun p => starφ (phiN Y p) hkl (atPoint ζ p)))) x y u =
      starφ (phiN Y (x, y)) hkl (atPoint ζ (x, y))
        (Fin.cons (Xv (i + 1)) (Fin.cons (Xv (i + 2)) (fun j => incYL (u j)))) := rfl
  rw [e1, pair_pt Y (x, y) i hkl hY]
  rfl

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
