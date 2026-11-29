import OMAStatements.S_mo_265468
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

/- Seed -/
namespace Balanced265468

open scoped BigOperators
abbrev p : ℕ := 65536
abbrev s : ℕ := p
abbrev B := Fin 4 × Fin s
abbrev F := B ⊕ (Fin p × Fin 2)

private def classOfB (a : B) : Fin 2 := if a.1.val < 2 then 0 else 1
private noncomputable def valueB (r : Fin 2) (b : B) : ℝ :=
  if r = 1 ∧ classOfB b = 0 then -(131071:ℝ)/131072 else 1
private noncomputable def D (a b : B) : ℝ := valueB (classOfB a) b

private lemma D_diag (a : B) : D a a = 1 := by
  by_cases h : a.1.val < 2 <;> norm_num [D, valueB, classOfB, h]

private lemma D_return (a : B) : (∑ b : B, D a b * D b a) = 1 := by
  rw [Fintype.sum_prod_type]
  by_cases h : a.1.val < 2 <;>
    norm_num [Fin.sum_univ_four, D, valueB, classOfB, h, s, p]

private noncomputable def delta (a b : B) : ℝ := if a = b then 1 else 0
private lemma delta_left (a : B) (f : B → ℝ) : (∑ b, delta a b * f b) = f a := by
  simp [delta, ite_mul]
private lemma delta_right (a : B) (f : B → ℝ) : (∑ b, f b * delta b a) = f a := by
  simp [delta, mul_ite]

noncomputable def M : Matrix (Fin p × B) (Fin p × B) ℝ := fun x y =>
  delta x.2 y.2 - (if x.1 < y.1 then D x.2 y.2 else 0)

noncomputable def L : Matrix (Fin p × B) F ℝ := fun x z =>
  match z with
  | .inl a => delta x.2 a
  | .inr (k,r) => if x.1 < k then (if classOfB x.2 = r then -1 else 0) else 0
noncomputable def R : Matrix F (Fin p × B) ℝ := fun z y =>
  match z with
  | .inl a => delta a y.2
  | .inr (k,r) => if k = y.1 then valueB r y.2 else 0

theorem seed_factor : M = L * R := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change delta a b - (if i < j then D a b else 0) =
    (∑ z : B, delta a z * delta z b) +
    ∑ z : Fin p × Fin 2,
      (if i < z.1 then (if classOfB a = z.2 then -1 else 0) else 0) *
      (if z.1 = j then valueB z.2 b else 0)
  rw [delta_left, Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hij : i < j <;> simp [hij, ite_mul, D, sub_eq_add_neg]

theorem seed_diag (x : Fin p × B) : M x x = 1 := by simp [M, delta]
theorem seed_lower (i j : Fin p) (a b : B) (h : j ≤ i) :
    M (i,a) (j,b) = if a = b then 1 else 0 := by simp [M, not_lt.mpr h, delta]
theorem seed_upperdiag (i j : Fin p) (a : B) (h : i < j) : M (i,a) (j,a) = 0 := by
  simp [M, h, D_diag, delta]

theorem seed_return (i j h : Fin p) (a : B) (hji : j < i) :
    (∑ b : B, M (j,a) (h,b) * M (h,b) (i,a)) = 0 := by
  by_cases h1 : j < h
  · by_cases h2 : h < i
    · simp only [M, h1, h2, if_true, sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [delta_left, delta_left, delta_right, D_return]
      simp [delta, D_diag]
    · simp only [M, h1, h2, if_true, if_false, sub_zero]
      rw [delta_right]
      simp [D_diag, delta]
  · have h2 : h < i := lt_of_le_of_lt (not_lt.mp h1) hji
    simp only [M, h1, h2, if_true, if_false, sub_zero]
    rw [delta_left]
    simp [D_diag, delta]

end Balanced265468

/- Balanced tensor -/
open scoped BigOperators

namespace Balanced265468

section Generic

variable {C Row B F : Type*} {p : ℕ}
  [Fintype C]

/-- Product of copies of an entry, with only the words in the image of w allowed. -/
noncomputable def weave (w : Row → C → Fin p)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ) :
    Matrix (Row × (C → B)) (Row × (C → B)) ℝ :=
  fun x y => ∏ i, M (w x.1 i,x.2 i) (w y.1 i,y.2 i)

theorem weave_diag (w : Row → C → Fin p) (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (hdiag : ∀ x, M x x = 1) (x : Row × (C → B)) : weave w M x x = 1 := by
  simp only [weave, hdiag, Finset.prod_const_one]

private theorem word_decrease (w : Row → C → Fin p) (hw : Function.Injective w)
    (z : ℕ) (hz : ∀ x, (∑ i, (w x i).val) = z) {x y : Row} (hxy : x ≠ y) :
    ∃ i, w y i < w x i := by
  classical
  by_contra h
  have hle (i : C) : w x i ≤ w y i := le_of_not_gt (fun hi => h ⟨i,hi⟩)
  apply hxy
  apply hw
  funext i
  refine le_antisymm (hle i) (le_of_not_gt ?_)
  intro hi
  have hh : (∑ j, (w x j).val) < ∑ j, (w y j).val :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ i,hi⟩
  rw [hz x,hz y] at hh
  exact (lt_irrefl _ hh)

variable [DecidableEq C]

theorem weave_off [Fintype Row] [Fintype B] [DecidableEq B] (w : Row → C → Fin p) (hw : Function.Injective w)
    (z : ℕ) (hz : ∀ x, (∑ i, (w x i).val) = z)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (hlo : ∀ (i j : Fin p) (a b : B), j ≤ i →
      M (i,a) (j,b) = if a=b then 1 else 0)
    (hup : ∀ (i j : Fin p) (a : B), i < j → M (i,a) (j,a)=0)
    (hreturn : ∀ (i j h : Fin p) (a : B), j < i →
      (∑ b : B, M (j,a) (h,b)*M (h,b) (i,a))=0)
    (x y : Row × (C → B)) (hne : x ≠ y) (hnz : weave w M x y ≠ 0) :
    weave w M y x = 0 ∧ (weave w M * weave w M) y x = 0 := by
  have hn (i : C) : M (w x.1 i,x.2 i) (w y.1 i,y.2 i) ≠ 0 := by
    intro h
    exact hnz (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hfirst : x.1 ≠ y.1 := by
    intro he
    apply hne
    refine Prod.ext he (funext fun i => ?_)
    by_contra ht
    apply hn i
    have hle : w y.1 i ≤ w x.1 i := by
      simpa only [he] using (le_rfl : w y.1 i ≤ w y.1 i)
    rw [hlo _ _ _ _ hle, if_neg ht]
  obtain ⟨i,hi⟩ := word_decrease w hw z hz hfirst
  have he : x.2 i = y.2 i := by
    by_contra h
    apply hn i
    rw [hlo _ _ _ _ hi.le, if_neg h]
  constructor
  · unfold weave
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← he]
    exact hup _ _ _ hi
  · rw [Matrix.mul_apply,Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    change (∑ d : C → B,
      (∏ j, M (w y.1 j,y.2 j) (w v j,d j)) *
      (∏ j, M (w v j,d j) (w x.1 j,x.2 j))) = 0
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (j : C) (b : B) =>
      M (w y.1 j,y.2 j) (w v j,b) * M (w v j,b) (w x.1 j,x.2 j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← he]
    exact hreturn _ _ _ _ hi

theorem weave_factor [Fintype F] (w : Row → C → Fin p)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (L : Matrix (Fin p × B) F ℝ) (R : Matrix F (Fin p × B) ℝ)
    (hfactor : M = L*R) :
    ∃ (LL : Matrix (Row × (C → B)) (C → F) ℝ)
      (RR : Matrix (C → F) (Row × (C → B)) ℝ), weave w M = LL * RR := by
  let LL : Matrix (Row × (C → B)) (C → F) ℝ := fun x d => ∏ i, L (w x.1 i,x.2 i) (d i)
  let RR : Matrix (C → F) (Row × (C → B)) ℝ := fun d y => ∏ i, R (d i) (w y.1 i,y.2 i)
  have hf : weave w M = LL * RR := by
    ext x y
    change (∏ i, M (w x.1 i,x.2 i) (w y.1 i,y.2 i)) =
      ∑ d : C → F, (∏ i, L (w x.1 i,x.2 i) (d i)) * (∏ i, R (d i) (w y.1 i,y.2 i))
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : C) (k : F) =>
      L (w x.1 i,x.2 i) k * R k (w y.1 i,y.2 i))]
    simp only [hfactor,Matrix.mul_apply]
  exact ⟨LL, RR, hf⟩

theorem weave_rank [Fintype Row] [Fintype B] [Fintype F] (w : Row → C → Fin p)
    (M : Matrix (Fin p × B) (Fin p × B) ℝ)
    (L : Matrix (Fin p × B) F ℝ) (R : Matrix F (Fin p × B) ℝ)
    (hfactor : M = L*R) : (weave w M).rank ≤ (Fintype.card F) ^ (Fintype.card C) := by
  obtain ⟨LL,RR,hf⟩ := weave_factor w M L R hfactor
  rw [hf]
  calc
    (LL * RR).rank ≤ LL.rank := Matrix.rank_mul_le_left LL RR
    _ ≤ Fintype.card (C → F) := Matrix.rank_le_card_width LL
    _ = _ := Fintype.card_fun

end Generic

end Balanced265468

/- Concrete witness -/
open scoped BigOperators

namespace Balanced265468

abbrev m : ℕ := 32768
abbrev W := (Fin m × Fin m) × (Fin 3 → B)

private def balancedWord (x : Fin m × Fin m) : Fin 3 → Fin p :=
  ![⟨x.1.val, x.1.isLt.trans (by decide)⟩,
    ⟨x.2.val, x.2.isLt.trans (by decide)⟩,
    ⟨p-1-x.1.val-x.2.val, by
      have hp : 0 < p := by decide
      omega⟩]

private theorem balancedWord_injective : Function.Injective balancedWord := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun v : Fin 3 → Fin p => (v 0).val) h
  · apply Fin.ext
    exact congrArg (fun v : Fin 3 → Fin p => (v 1).val) h

private theorem balancedWord_sum (x : Fin m × Fin m) :
    (∑ i, (balancedWord x i).val) = p-1 := by
  rw [Fin.sum_univ_three]
  change x.1.val + x.2.val + (65536-1-x.1.val-x.2.val) = 65536-1
  have hx : x.1.val < 32768 := x.1.isLt
  have hy : x.2.val < 32768 := x.2.isLt
  omega

noncomputable def concrete : Matrix W W ℝ := weave balancedWord M

theorem concrete_diag (x : W) : concrete x x = 1 :=
  weave_diag balancedWord M seed_diag x

theorem concrete_off (x y : W) (hne : x≠y) (hnz : concrete x y≠0) :
    concrete y x=0 ∧ (concrete*concrete) y x=0 :=
  weave_off balancedWord balancedWord_injective (p-1) balancedWord_sum M
    seed_lower seed_upperdiag seed_return x y hne hnz

theorem concrete_rank : concrete.rank ≤ (Fintype.card F)^3 := by
  simpa only [concrete, Fintype.card_fin] using weave_rank balancedWord M L R seed_factor

end Balanced265468

/- Exact endpoint -/
private theorem admissibleSubmatrix {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin n ≃ I) (A : Matrix I I ℝ)
    (hdiag : ∀ x, A x x = 1)
    (hoff : ∀ x y, x ≠ y → A x y ≠ 0 → A y x = 0 ∧ (A * A) y x = 0) :
    OMA.S_mo_265468.Admissible (A.submatrix e e) := by
  refine ⟨fun i => hdiag (e i), ?_⟩
  intro i j hij hA
  obtain ⟨h₁,h₂⟩ := hoff (e i) (e j) (fun he => hij (e.injective he)) hA
  refine ⟨h₁, ?_⟩
  rw [Matrix.submatrix_mul_equiv A A e e e, Matrix.submatrix_apply]
  exact h₂

private theorem counterexampleByCard {I : Type*} [Fintype I]
    (B : Matrix I I ℝ) (r : ℕ)
    (hdiag : ∀ x, B x x = 1)
    (hoff : ∀ x y, x ≠ y → B x y ≠ 0 → B y x = 0 ∧ (B * B) y x = 0)
    (hrank : B.rank ≤ r) (hgap : r^3 < (Fintype.card I)^2) :
    ¬ (type_of% @OMA.S_mo_265468.main) := by
  intro h
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have ha := h (Fintype.card I) (B.submatrix e e) (admissibleSubmatrix e B hdiag hoff)
  rw [Matrix.rank_submatrix] at ha
  exact (not_lt_of_ge ha) ((Nat.pow_le_pow_left hrank 3).trans_lt hgap)

/-- The gap follows from cardinality formulas, without enumerating the witness. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265468.main) := by
  have hgap : ((Fintype.card Balanced265468.F) ^ 3) ^ 3 <
      (Fintype.card Balanced265468.W) ^ 2 := by
    simp only [Balanced265468.p, Balanced265468.s, Balanced265468.m,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    decide
  exact @counterexampleByCard Balanced265468.W _ Balanced265468.concrete _
    Balanced265468.concrete_diag Balanced265468.concrete_off Balanced265468.concrete_rank hgap
