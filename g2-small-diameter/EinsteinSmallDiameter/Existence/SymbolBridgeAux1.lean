import EinsteinSmallDiameter.G2.HodgeWedge
import Mathlib.Data.List.Sublists

/-!
# Symbol bridge, generic part: increasing coefficients of forms on `ℝ⁷`

For `k`-forms on `ℝ⁷` (`E7 [⋀^Fin k]→L[ℝ] ℝ`) and an index system `I : SBIdx k N` (all strictly
increasing `k`-tuples, `N = C(7,k)`): the inner product of forms (`inner_sb`), the Hodge star of `o7`
(`star_sb`) and the coefficient map (`coefEquiv`, an equivalence onto `ℝᴺ`) in coefficients
`ω(e_{tₙ})`. Used by `SymbolBridge.lean` (bridge between the Lean operator of the flat linearised
problem and the table `dTSym6`). Proof by the orthonormal basis `OrthonormalBasis.exteriorPower`.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-- An index system for the coefficients of `k`-forms: all strictly increasing tuples. -/
structure SBIdx (k N : ℕ) where
  t : Fin N → Fin k → Fin 7
  mono : ∀ n, StrictMono (t n)
  inj : Function.Injective t
  card : N = Nat.choose 7 k

namespace SBIdx
variable {k N : ℕ} (I : SBIdx k N)

def emb (n : Fin N) : Fin k ↪o Fin 7 := OrderEmbedding.ofStrictMono (I.t n) (I.mono n)

theorem emb_inj : Function.Injective I.emb := by
  intro a b h
  apply I.inj
  funext i
  exact congrArg (fun f : Fin k ↪o Fin 7 => f i) h

theorem emb_bij : Function.Bijective I.emb := by
  apply (emb_inj I).bijective_of_nat_card_le
  have h1 : Nat.card (Fin k ↪o Fin 7) = Nat.choose 7 k := by
    rw [Nat.card_congr (Set.powersetCard.ofFinEmbEquiv (I := Fin 7) (n := k)), Set.powersetCard.card]
    simp
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_fin, I.card]

/-- Reindexing of sums over `k`-embeddings by the index system. -/
theorem sum_emb (F : (Fin k ↪o Fin 7) → ℝ) :
    ∑ f, F f = ∑ n : Fin N, F (I.emb n) :=
  (Fintype.sum_bijective I.emb I.emb_bij _ _ (fun _ => rfl)).symm

/-- The orthonormal basis vector of `⋀ᵏ` attached to an embedding. -/
theorem basis_apply (f : Fin k ↪o Fin 7) :
    (eb.exteriorPower k) (Set.powersetCard.ofFinEmbEquiv f) = ιMulti ℝ k (fun i => e (f i)) := by
  have h1 := OrthonormalBasis.toBasis_exteriorPower (eb) k
  have h2 : (eb.exteriorPower k) (Set.powersetCard.ofFinEmbEquiv f) =
      (eb.exteriorPower k).toBasis (Set.powersetCard.ofFinEmbEquiv f) :=
    (congrFun (OrthonormalBasis.coe_toBasis _) _).symm
  rw [h2, h1, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  congr 1
  funext i
  exact eb_apply _

/-- Inner product of forms in increasing coefficients. -/
theorem inner_sb (α β : E7 [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner E7 k α β =
      ∑ n : Fin N, α (fun i => e (I.t n i)) * β (fun i => e (I.t n i)) := by
  rw [alternatingFormInner_apply]
  have := (eb.exteriorPower k).sum_inner_mul_inner ((alternatingFormEquiv E7 k).symm α)
    ((alternatingFormEquiv E7 k).symm β)
  rw [← this]
  rw [← (Set.powersetCard.ofFinEmbEquiv (I := Fin 7) (n := k)).sum_comp, I.sum_emb]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [basis_apply, inner_alternatingFormEquiv_symm_ιMulti, real_inner_comm,
    inner_alternatingFormEquiv_symm_ιMulti]
  rfl

/-- The Hodge star of `o7` in increasing coefficients:
`(⋆ω)(w) = ∑ₙ ω(e_{tₙ}) vol(e_{tₙ}, w)`. -/
theorem star_sb {l : ℕ} (h : k + l = 7) (ω : E7 [⋀^Fin k]→L[ℝ] ℝ) (w : Fin l → E7) :
    o7.formHodgeStar (deg7 h) ω w =
      ∑ n : Fin N, ω (fun i => e (I.t n i)) *
        o7.volumeForm (Fin.append (fun i => e (I.t n i)) w ∘ Fin.cast h.symm) := by
  set x := (alternatingFormEquiv E7 k).symm ω with hx
  have hω : ω = alternatingFormEquiv E7 k (∑ s, ⟪(eb.exteriorPower k) s, x⟫ • (eb.exteriorPower k) s) := by
    rw [(eb.exteriorPower k).sum_repr', hx]; simp
  have key : o7.formHodgeStar (deg7 h) ω w = o7.formHodgeStar (deg7 h)
      (alternatingFormEquiv E7 k (∑ s, ⟪(eb.exteriorPower k) s, x⟫ • (eb.exteriorPower k) s)) w :=
    congrArg (fun β => o7.formHodgeStar (deg7 h) β w) hω
  rw [key, map_sum, map_sum, ContinuousAlternatingMap.sum_apply]
  rw [← (Set.powersetCard.ofFinEmbEquiv (I := Fin 7) (n := k)).sum_comp, I.sum_emb]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [basis_apply, map_smul, map_smul, ContinuousAlternatingMap.smul_apply,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, smul_eq_mul, real_inner_comm,
    inner_alternatingFormEquiv_symm_ιMulti]
  rfl

/-- The coefficient vector of a form on the index system. -/
noncomputable def coef (ω : E7 [⋀^Fin k]→L[ℝ] ℝ) : Fin N → ℝ := fun n => ω (fun i => e (I.t n i))

/-- The coefficient map as a linear map. -/
noncomputable def coefL : (E7 [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := I.coef
  map_add' a b := by funext n; simp [coef]
  map_smul' c a := by funext n; simp [coef]

theorem coefL_inj : Function.Injective I.coefL := by
  intro f g h
  refine ext_increasing f g (fun J hJ => ?_)
  obtain ⟨n, hn⟩ := I.emb_bij.2 (OrderEmbedding.ofStrictMono J hJ)
  have hJ' : J = I.t n := by
    funext i
    exact (congrArg (fun f : Fin k ↪o Fin 7 => f i) hn).symm
  rw [hJ']
  exact congrFun h n

theorem finrank_alt (I : SBIdx k N) : finrank ℝ (E7 [⋀^Fin k]→L[ℝ] ℝ) = N := by
  rw [← LinearEquiv.finrank_eq (alternatingFormEquiv E7 k), finrank_eq_card_basis (eb.exteriorPower k).toBasis,
    Fintype.card_eq_nat_card, Set.powersetCard.card, I.card]
  simp

/-- The coefficient map is a linear equivalence onto `ℝᴺ`. -/
noncomputable def coefEquiv : (E7 [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  LinearEquiv.ofBijective I.coefL
    ⟨I.coefL_inj, by
      have : FiniteDimensional ℝ (E7 [⋀^Fin k]→L[ℝ] ℝ) :=
        Module.Finite.equiv (alternatingFormEquiv E7 k)
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_alt I]; simp)).1 I.coefL_inj⟩

section Stage
variable {N' : ℕ}

/-- `I` has a unique member equal to a strictly increasing tuple. -/
theorem exists_unique (I : SBIdx k N) (J : Fin k → Fin 7) (hJ : StrictMono J) :
    ∃ n, I.t n = J ∧ ∀ n', I.t n' = J → n' = n := by
  obtain ⟨n, hn⟩ := I.emb_bij.2 (OrderEmbedding.ofStrictMono J hJ)
  have h : I.t n = J := by
    funext i
    exact congrArg (fun f : Fin k ↪o Fin 7 => f i) hn
  exact ⟨n, h, fun n' h' => I.inj (h'.trans h.symm)⟩

/-- Integer matrix of `ω ↦ dx^j ∧ ω` on increasing coefficients (from `k` to `k+1`-forms). -/
def wd (I : SBIdx k N) (I' : SBIdx (k + 1) N') (j : Fin 7) (m : Fin N') (n : Fin N) : ℤ :=
  ∑ r : Fin (k + 1), if I'.t m r = j ∧ I.t n = (fun i => I'.t m (r.succAbove i)) then (-1) ^ (r : ℕ) else 0

theorem dAlt (I : SBIdx k N) (I' : SBIdx (k + 1) N') (j : Fin 7) (ω : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (m : Fin N') :
    ContinuousAlternatingMap.alternatizeUncurryFin ((coord j).smulRight ω :
        E7 →L[ℝ] E7 [⋀^Fin k]→L[ℝ] ℝ) (fun i => e (I'.t m i)) =
      ∑ n, (I.wd I' j m n : ℝ) * ω (fun i => e (I.t n i)) := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [wd, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨n0, hn0, hu⟩ := I.exists_unique (fun i => I'.t m (r.succAbove i))
    ((I'.mono m).comp (Fin.strictMono_succAbove r))
  rw [Finset.sum_eq_single n0]
  · by_cases h : I'.t m r = j
    · simp [h, hn0, ContinuousLinearMap.smulRight_apply]
      rfl
    · simp [h, Ne.symm h, ContinuousLinearMap.smulRight_apply]
  · intro n _ hn
    have : ¬ (I'.t m r = j ∧ I.t n = (fun i => I'.t m (r.succAbove i))) := fun h => hn (hu n h.2)
    simp [this]
  · simp

end Stage

end SBIdx

/-- Increasing `k`-tuples in lexicographic order (as lists). -/
def sbTupList (k : ℕ) : List (List (Fin 7)) := ((List.finRange 7).sublistsLen k).reverse

/-- The `n`-th increasing `k`-tuple (lexicographic order). -/
def sbT (k n : ℕ) (i : Fin k) : Fin 7 := ((sbTupList k).getD n []).getD i 0

/-- Increasing triples (35). -/
def sbIdx3 : SBIdx 3 35 where
  t n i := sbT 3 n i
  mono := by decide
  inj := by decide
  card := by decide

/-- Increasing singletons (7). -/
def sbIdx1 : SBIdx 1 7 where
  t n i := sbT 1 n i
  mono := by decide
  inj := by decide
  card := by decide
/-- Increasing pairs (21). -/
def sbIdx2 : SBIdx 2 21 where
  t n i := sbT 2 n i
  mono := by decide
  inj := by decide
  card := by decide
/-- Increasing quadruples (35). -/
def sbIdx4 : SBIdx 4 35 where
  t n i := sbT 4 n i
  mono := by decide
  inj := by decide
  card := by decide
/-- Increasing quintuples (21). -/
def sbIdx5 : SBIdx 5 21 where
  t n i := sbT 5 n i
  mono := by decide
  inj := by decide
  card := by decide

namespace SBIdx
variable {k N N' : ℕ}

/-- Sparse form of `dAlt`: `(dx^j ∧ ω)(e_{t'ₘ}) = ∑ᵣ [t'ₘ r = j] (-1)^r ω(e_{t (sub m r)})`,
for any `sub` selecting the face `t'ₘ ∘ succAbove r`. -/
theorem dAlt_sub (I : SBIdx k N) (I' : SBIdx (k + 1) N') (sub : Fin N' → Fin (k + 1) → Fin N)
    (hsub : ∀ m r, I.t (sub m r) = fun i => I'.t m (r.succAbove i)) (j : Fin 7)
    (ω : E7 [⋀^Fin k]→L[ℝ] ℝ) (m : Fin N') :
    ContinuousAlternatingMap.alternatizeUncurryFin ((coord j).smulRight ω :
        E7 →L[ℝ] E7 [⋀^Fin k]→L[ℝ] ℝ) (fun i => e (I'.t m i)) =
      ∑ r : Fin (k + 1), if I'.t m r = j then ((-1 : ℝ) ^ (r : ℕ)) * ω (fun i => e (I.t (sub m r) i))
        else 0 := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : I'.t m r = j
  · simp only [h, ite_true, ContinuousLinearMap.smulRight_apply, hsub]
    simp [E7.coord_e]
    rfl
  · simp [h, Ne.symm h, ContinuousLinearMap.smulRight_apply]

end SBIdx

/-- `vol(e_a, e_b)` as an integer (sign of the permutation `(a, b)`, `0` if an index repeats). -/
def sbSg {k l : ℕ} (h : k + l = 7) (a : Fin k → Fin 7) (b : Fin l → Fin 7) : ℤ :=
  -(sgnProd (List.ofFn fun i : Fin 7 => ((Fin.append a b (Fin.cast h.symm i) : Fin 7) : ℕ)))

theorem sb_vol_sg {k l : ℕ} (h : k + l = 7) (a : Fin k → Fin 7) (b : Fin l → Fin 7) :
    o7.volumeForm (Fin.append (fun i => e (a i)) (fun i => e (b i)) ∘ Fin.cast h.symm) =
      (sbSg h a b : ℝ) := by
  have : (Fin.append (fun i => e (a i)) (fun i => e (b i)) ∘ Fin.cast h.symm) =
      fun i => e (Fin.append a b (Fin.cast h.symm i)) := by
    funext i
    simp only [Function.comp_apply]
    have hap : ∀ i : Fin (k + l), Fin.append (fun i => e (a i)) (fun i => e (b i)) i =
        e (Fin.append a b i) := by
      intro i
      refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> simp [Fin.append_left, Fin.append_right]
    exact hap _
  rw [this, vol_e_comp, sbSg]
  push_cast
  rfl

theorem SBIdx.star_sg {k N l N' : ℕ} (I : SBIdx k N) (I' : SBIdx l N') (h : k + l = 7)
    (ω : E7 [⋀^Fin k]→L[ℝ] ℝ) (m : Fin N') :
    o7.formHodgeStar (deg7 h) ω (fun i => e (I'.t m i)) =
      ∑ n : Fin N, (sbSg h (I.t n) (I'.t m) : ℝ) * ω (fun i => e (I.t n i)) := by
  rw [I.star_sb h ω]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sb_vol_sg, mul_comm]


end Existence
end EinsteinSmallDiameter
