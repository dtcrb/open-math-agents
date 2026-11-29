import OMAStatements.S_mo_328013
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-!
# A positive triangular inversion proves Cigler's q-determinant conjecture

The columns enumerate weakly increasing words, excluding simultaneous use of both endpoint letters. Eliminating one endpoint gives a positive transition between nested alphabets. Apply the same triangular argument to the unshifted and shifted alphabets for the two proposed determinants.

Problem: https://mathoverflow.net/questions/328013
-/

namespace CiglerPos

open Polynomial

private def potential (n t : ℕ) : ℕ := t*(2*n+3-t)

def twoStep (t : ℤ) : ℕ := 2 * (t*(t-1)/2).toNat

private lemma twoStep_cast (t : ℤ) : (twoStep t : ℤ) = t*(t-1) := by
  have hn : 0 ≤ t * (t-1) := by
    by_cases h : 0 < t
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hd : 2 ∣ t * (t - 1) := (Int.even_mul_pred_self t).two_dvd
  exact_mod_cast (show (2:ℤ) * ((t * (t-1) / 2).toNat : ℤ) = t*(t-1) by
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn (by decide)), Int.mul_ediv_cancel' hd])

private lemma pot_eq {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ i) :
    potential n j + 2 + (2*(n-j))*(i-j) =
      potential n i + twoStep ((i:ℤ)-1-j) := by
  unfold potential
  have hjn : j ≤ n := by omega
  have hpi : i ≤ 2*n+3 := by omega
  have hpj : j ≤ 2*n+3 := by omega
  zify [Nat.cast_sub hjn, Nat.cast_sub hj, Nat.cast_sub hpi, Nat.cast_sub hpj]
  rw [twoStep_cast]
  ring

private theorem potential_sum (n : ℕ) :
    (∑ i : Fin n, potential n (i.val+1)) =
    (∑ j : Fin n, (potential n j.val + 2)) + n*(n+1) := by
  have sum_step :
      (∑ i : Fin n, potential n (i.val+1)) + potential n 0 =
      (∑ i : Fin n, potential n i.val) + potential n n := by
    calc
      _ = ∑ i : Fin (n+1), potential n i.val := by
        rw [Fin.sum_univ_succ]
        simp [add_comm]
      _ = _ := by rw [Fin.sum_univ_castSucc]; rfl
  simp only [potential, zero_mul, add_zero] at sum_step
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold potential
  have hn : 2*n+3-n=n+3 := by omega
  rw [hn] at sum_step
  nlinarith

/-- The positive translated alphabet near the bottom of the Toeplitz-Hessenberg minor
differs from the second Cigler determinant by a harmless monomial. -/
theorem translated_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ[X])
    (hz : ∀ i j : Fin n, i.val+1 < j.val → A i j=0) :
    (Matrix.of fun i j : Fin n => (Polynomial.X : ℚ[X]) ^
      ((2*(n-j.val))*(i.val+1-j.val)) * A i j).det =
      (Polynomial.X : ℚ[X])^(n*(n+1)) *
      (Matrix.of fun i j : Fin n => (Polynomial.X : ℚ[X]) ^
        (twoStep ((i.val:ℤ)-j.val)) * A i j).det := by
  let B : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
    Polynomial.X^((2*(n-j.val))*(i.val+1-j.val)) * A i j
  let E : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
    Polynomial.X^(twoStep ((i.val:ℤ)-j.val)) * A i j
  change B.det = _ * E.det
  have he : (Matrix.of fun i j : Fin n => (Polynomial.X : ℚ[X])^(potential n j.val+2) * B i j) =
      Matrix.of fun i j : Fin n => (Polynomial.X : ℚ[X])^(potential n (i.val+1)) * E i j := by
    apply Matrix.ext
    intro i j
    by_cases hj : j.val ≤ i.val+1
    · simp only [B,E,Matrix.of_apply,← mul_assoc,← pow_add]
      congr 2
      simpa using (pot_eq (n:=n) (i:=i.val+1) (j:=j.val) i.isLt hj)
    · simp [B,E,hz i j (by omega)]
  have detEq := congrArg Matrix.det he
  rw [Matrix.det_mul_row, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, potential_sum, pow_add, mul_assoc] at detEq
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) detEq

end CiglerPos

namespace CiglerPos

variable {R : Type*} [CommRing R] {n : ℕ}

private lemma signSquare (j : ℕ) : (-1 : R)^j * (-1)^j = 1 := by
  rw [← mul_pow]
  simp

noncomputable def minorCoeff (H : Matrix (Fin (n+1)) (Fin (n+1)) R) (j : ℕ) : R :=
  if hj : j < n+1 then (-1)^j * H.adjugate ⟨j,hj⟩ 0 else 0

lemma minorCoeff_fin (H : Matrix (Fin (n+1)) (Fin (n+1)) R) (j : Fin (n+1)) :
    minorCoeff H j.val = (-1)^j.val * H.adjugate j 0 := by
  simp [minorCoeff,j.isLt]

lemma minorCoeff_last (H : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    minorCoeff H n = (H.submatrix Fin.succ Fin.castSucc).det := by
  change minorCoeff H (Fin.last n).val = _
  rw [minorCoeff_fin,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have h0 : (0 : Fin (n+1)).succAbove = Fin.succ := funext Fin.zero_succAbove
  simp only [Fin.val_zero, zero_add, Fin.succAbove_last, h0, ← mul_assoc, signSquare, one_mul]

/-- The cofactor column of a unitriangular matrix gives the coefficient identity for
its signed generating series. All operations use only a finite truncation. -/
theorem minorCoeff_series (H : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (ht : ∀ i j, i < j → H i j = 0) (hd : ∀ i, H i i = 1)
    (S : ℕ → PowerSeries R)
    (hs : ∀ i j : Fin (n+1), PowerSeries.coeff i.val (S j.val) =
      (-1 : R)^(i.val+j.val) * H i j) :
    ∀ i ≤ n, PowerSeries.coeff i
      (∑ j ∈ Finset.range (n+1), PowerSeries.C (minorCoeff H j) * S j) =
        PowerSeries.coeff i 1 := by
  intro t ht0
  let i : Fin (n+1) := ⟨t,by omega⟩
  have hh : H.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular H (fun i j hij => ht i j hij)]
    simp [hd]
  have hA := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) R => B i 0) (Matrix.mul_adjugate H)
  change (H * H.adjugate) i 0 = (H.det • (1 : Matrix (Fin (n+1)) (Fin (n+1)) R)) i 0 at hA
  simp only [Matrix.mul_apply, hh, one_smul, Matrix.one_apply] at hA
  change PowerSeries.coeff i.val _ = PowerSeries.coeff i.val 1
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [map_sum, PowerSeries.coeff_C_mul, hs, minorCoeff_fin, pow_add]
  calc
    _ = (-1:R)^i.val * ∑ j, H i j * H.adjugate j 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ((-1:R)^j.val * (-1)^j.val) * ((-1)^i.val * (H i j * H.adjugate j 0)) := by ring
        _ = _ := by rw [signSquare,one_mul]
    _ = _ := by
      rw [hA, PowerSeries.coeff_one]
      by_cases e : i = 0
      · simp [e]
      · have ee : i.val ≠ 0 := fun he => e (Fin.ext he)
        simp [e,ee]

end CiglerPos

namespace CiglerPos

open PowerSeries Finset
open scoped BigOperators

variable {R ι : Type*} [CommRing R]

noncomputable def geom (w : R) : PowerSeries R :=
  PowerSeries.mk fun n => (-w)^n

noncomputable def kernel (w : ι → R) (S : Finset ι) : PowerSeries R :=
  ∏ i ∈ S, geom (w i)

theorem geom_cancel (w : R) : (1 + PowerSeries.C w * PowerSeries.X) * geom w = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [add_mul, mul_assoc, geom]
  | succ n =>
    simp [add_mul, mul_assoc, geom, pow_succ', PowerSeries.coeff_one]

theorem kernel_insert_cancel [DecidableEq ι] (w : ι → R) (S : Finset ι) (i : ι)
    (hi : i ∉ S) : (1 + PowerSeries.C (w i) * PowerSeries.X) * kernel w (insert i S) = kernel w S := by
  simp only [kernel, Finset.prod_insert hi, ← mul_assoc, geom_cancel, one_mul]

theorem kernel_coeff_zero (w : ι → R) (S : Finset ι) : PowerSeries.coeff 0 (kernel w S) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [kernel, geom]

private noncomputable def col (w : ι → R) (j : ℕ) (S : Finset ι) : PowerSeries R :=
  PowerSeries.X^j * kernel w S

private theorem coeff_col_lt (w : ι → R) {i j : ℕ} (h : i < j) (S : Finset ι) :
    PowerSeries.coeff i (col w j S) = 0 := by
  simp [col, PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr h]

private theorem coeff_col_self (w : ι → R) (j : ℕ) (S : Finset ι) :
    PowerSeries.coeff j (col w j S) = 1 := by
  simpa [col, PowerSeries.coeff_X_pow_mul'] using kernel_coeff_zero w S

private noncomputable def extract (A : ℕ → Finset ι) (w : ι → R) (n : ℕ) :
    PowerSeries R →ₗ[R] R :=
  PowerSeries.coeff n -
    ∑ j : Fin n, PowerSeries.coeff n (col w j.val (A j.val)) • extract A w j.val
termination_by n
decreasing_by exact j.isLt

private theorem extract_apply (A : ℕ → Finset ι) (w : ι → R) (n : ℕ) (f : PowerSeries R) :
    extract A w n f = PowerSeries.coeff n f -
      ∑ j : Fin n, PowerSeries.coeff n (col w j.val (A j.val)) * extract A w j.val f := by
  rw [extract]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem extract_congr (A : ℕ → Finset ι) (w : ι → R) (n : ℕ) (f g : PowerSeries R)
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    extract A w n f = extract A w n g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [extract_apply A w n f, extract_apply A w n g, h n le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j.val j.isLt (fun k hk => h k (by omega))]

private theorem extract_high (A : ℕ → Finset ι) (w : ι → R) {n j : ℕ} (h : n < j)
    (S : Finset ι) : extract A w n (col w j S) = 0 := by
  rw [← map_zero (extract A w n)]
  apply extract_congr A w
  intro k hk
  simp [coeff_col_lt w (lt_of_le_of_lt hk h) S]

private theorem extract_col (A : ℕ → Finset ι) (w : ι → R) (n j : ℕ) :
    extract A w n (col w j (A j)) = if n = j then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [extract_apply]
    obtain hj | hj | hj := lt_trichotomy j n
    · let j' : Fin n := ⟨j, hj⟩
      have hsum : (∑ a : Fin n, PowerSeries.coeff n (col w a.val (A a.val)) *
          extract A w a.val (col w j (A j))) = PowerSeries.coeff n (col w j (A j)) := by
        rw [Finset.sum_eq_single j']
        · simp [j', ih j hj]
        · intro a ha hne
          have hv : a.val ≠ j := fun e => hne (Fin.ext e)
          simp [ih a.val a.isLt, hv]
        · simp
      simp [hsum, Nat.ne_of_gt hj]
    · subst j
      have hsum : (∑ a : Fin n, PowerSeries.coeff n (col w a.val (A a.val)) *
          extract A w a.val (col w n (A n))) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        simp [ih a.val a.isLt, Nat.ne_of_lt a.isLt]
      simp [hsum, coeff_col_self]
    · have hsum : (∑ a : Fin n, PowerSeries.coeff n (col w a.val (A a.val)) *
          extract A w a.val (col w j (A j))) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have ha' : a.val < j := lt_trans a.isLt hj
        simp [ih a.val a.isLt, Nat.ne_of_lt ha']
      simp [hsum, coeff_col_lt w hj, Nat.ne_of_lt hj]

private theorem col_insert [DecidableEq ι] (w : ι → R) (j : ℕ) (S : Finset ι) (x : ι)
    (hx : x ∉ S) :
    col w j S = col w j (insert x S) + w x • col w (j+1) (insert x S) := by
  change PowerSeries.X^j * kernel w S = _
  rw [← kernel_insert_cancel w S x hx]
  simp only [col, mul_add, add_mul, one_mul, pow_succ, PowerSeries.smul_eq_C_mul]
  ring

private theorem extract_mem [DecidableEq ι] (T : Subsemiring R) (A : ℕ → Finset ι) (w : ι → R)
    (hA : Monotone A) (hw : ∀ x, w x ∈ T) (n j : ℕ) (S : Finset ι) (hS : S ⊆ A j) :
    extract A w n (col w j S) ∈ T := by
  by_cases hnj : n < j
  · rw [extract_high A w hnj S]
    exact T.zero_mem
  by_cases hSA : S = A j
  · subst S
    rw [extract_col]
    split
    · exact T.one_mem
    · exact T.zero_mem
  have hs : ¬ A j ⊆ S := fun h => hSA (Finset.Subset.antisymm hS h)
  obtain ⟨x, hxA, hxS⟩ := Finset.not_subset.mp hs
  let D := insert x S
  have hD : D ⊆ A j := Finset.insert_subset_iff.mpr ⟨hxA,hS⟩
  have hD' : D ⊆ A (j+1) := hD.trans (hA (Nat.le_succ j))
  have hcard : (A j \ D).card < (A j \ S).card := by
    have e : A j \ D = (A j \ S).erase x := by
      ext z
      simp only [D, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [e]
    exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hxA,hxS⟩)
  rw [col_insert w j S x hxS, map_add, map_smul, smul_eq_mul]
  apply T.add_mem
  · exact extract_mem T A w hA hw n j D hD
  · exact T.mul_mem (hw x) (extract_mem T A w hA hw n (j+1) D hD')
termination_by (n+1-j, (A j \ S).card)
decreasing_by
  · exact Prod.Lex.right _ hcard
  · exact Prod.Lex.left _ _ (by omega)

noncomputable def correctionColumn (A C : ℕ → Finset ι) (w : ι → R)
    (u : ℕ → R) (j : ℕ) : PowerSeries R :=
  PowerSeries.X^j * (kernel w (A j) - PowerSeries.C (u j) * PowerSeries.X * kernel w (C j))

private theorem correction_eq (A C : ℕ → Finset ι) (w : ι → R) (u : ℕ → R) (j : ℕ) :
    correctionColumn A C w u j = col w j (A j) - u j • col w (j+1) (C j) := by
  simp only [correctionColumn, col, mul_sub, PowerSeries.smul_eq_C_mul, pow_succ]
  ring

private theorem diagonal_sum (A : ℕ → Finset ι) (w : ι → R) (d : ℕ → R) (N n : ℕ)
    (hn : n ≤ N) :
    (∑ j ∈ Finset.range (N+1), d j * extract A w n (col w j (A j))) = d n := by
  rw [Finset.sum_eq_single n]
  · simp [extract_col]
  · intro j _ hj
    simp [extract_col, Ne.symm hj]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- If a truncated inverse uses columns with nested alphabets and a single
positive correction, its signed inverse coefficients are positive. -/
theorem positive_inverse (T : Subsemiring R) (A C : ℕ → Finset ι) (w : ι → R)
    (u d : ℕ → R) (hA : Monotone A) (hC : ∀ j, C j ⊆ A (j+1))
    (hw : ∀ x, w x ∈ T) (hu : ∀ j, u j ∈ T) {N : ℕ}
    (h : ∀ i ≤ N,
      PowerSeries.coeff i (∑ j ∈ Finset.range (N+1),
        PowerSeries.C (d j) * correctionColumn A C w u j) = PowerSeries.coeff i 1)
    (n : ℕ) (hn : n ≤ N) : d n ∈ T := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := extract_congr A w n
      (∑ j ∈ Finset.range (N+1), PowerSeries.C (d j) * correctionColumn A C w u j)
      1 (fun i hi => h i (hi.trans hn))
    simp only [correction_eq, ← PowerSeries.smul_eq_C_mul, map_sum, map_smul,
      map_sub, smul_eq_mul, mul_sub] at he
    rw [Finset.sum_sub_distrib, diagonal_sum A w d N n hn] at he
    rw [sub_eq_iff_eq_add.mp he]
    apply T.add_mem
    · have e : col w 0 ∅ = (1 : PowerSeries R) := by simp [col,kernel]
      rw [← e]
      exact extract_mem T A w hA hw n 0 ∅ (Finset.empty_subset _)
    · apply T.sum_mem
      intro j hj
      by_cases hjn : j < n
      · exact T.mul_mem (ih j hjn (hjn.le.trans hn))
          (T.mul_mem (hu j) (extract_mem T A w hA hw n (j+1) (C j) (hC j)))
      · rw [extract_high A w (by omega : n < j+1) (C j), mul_zero, mul_zero]
        exact T.zero_mem

end CiglerPos

namespace CiglerPos

variable {R ι : Type*} [CommRing R]

/-- A corrected inverse-product column gives a positive shifted minor, provided its
signed coefficients have been identified (the support starts at the diagonal). -/
theorem positive_minor (T : Subsemiring R) (A C : ℕ → Finset ι) (w : ι → R)
    (u : ℕ → R) (n : ℕ) (F : ℕ → ℕ → R) (hA : Monotone A)
    (hC : ∀ j, C j ⊆ A (j+1)) (hw : ∀ i, w i ∈ T) (hu : ∀ j, u j ∈ T)
    (hd : ∀ j ≤ n, F j 0 = 1)
    (hh : ∀ j ≤ n, ∀ m : ℕ, (-1 : R)^m * PowerSeries.coeff m
      (kernel w (A j) - PowerSeries.C (u j) * PowerSeries.X * kernel w (C j)) = F j m) :
    (Matrix.of fun i j : Fin n =>
      if j.val ≤ i.val+1 then F j.val (i.val+1-j.val) else 0).det ∈ T := by
  let H : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j =>
    if j.val ≤ i.val then F j.val (i.val-j.val) else 0
  have ht : ∀ i j : Fin (n+1), i < j → H i j = 0 := by
    intro i j hij
    simp only [H, Matrix.of_apply, if_neg (show ¬ j.val ≤ i.val by omega)]
  have hdiag : ∀ i : Fin (n+1), H i i = 1 := by
    intro i
    simp [H,hd _ (by omega : i.val ≤ n)]
  have hc : ∀ i j : Fin (n+1),
      PowerSeries.coeff i.val (correctionColumn A C w u j.val) =
      (-1 : R)^(i.val+j.val) * H i j := by
    intro i j
    rw [correctionColumn, PowerSeries.coeff_X_pow_mul']
    by_cases hji : j.val ≤ i.val
    · simp only [if_pos hji, H, Matrix.of_apply]
      rw [← hh _ (by omega) (i.val-j.val), ← mul_assoc, ← pow_add,
        show i.val+j.val+(i.val-j.val)=2*i.val by omega, pow_mul]
      simp
    · simp only [H, Matrix.of_apply, if_neg hji, mul_zero]
  have hm := minorCoeff_series H ht hdiag _ hc
  have hp := positive_inverse T A C w u (minorCoeff H) hA hC hw hu hm n le_rfl
  rw [minorCoeff_last] at hp
  exact hp

end CiglerPos

noncomputable section
open Polynomial
namespace CiglerPos

/-- Polynomials with all coefficients nonnegative form a subsemiring. -/
def polyCone : Subsemiring ℚ[X] where
  carrier := {p | ∀ n, 0 ≤ p.coeff n}
  zero_mem' := by intro n; simp
  one_mem' := by
    intro n
    rw [Polynomial.coeff_one]
    split <;> norm_num
  add_mem' := by
    intro a b ha hb n
    rw [Polynomial.coeff_add]
    exact add_nonneg (ha n) (hb n)
  mul_mem' := by
    intro a b ha hb n
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j.1) (hb j.2)

@[simp] theorem mem_polyCone (p : ℚ[X]) :
    p ∈ polyCone ↔ ∀ n, 0 ≤ p.coeff n := Iff.rfl

theorem X_pow_mem_polyCone (e : ℕ) : (Polynomial.X : ℚ[X])^e ∈ polyCone := by
  intro n
  rw [Polynomial.coeff_X_pow]
  split <;> norm_num

theorem mem_of_X_pow_mul {a : ℚ[X]} (e : ℕ)
    (h : (Polynomial.X : ℚ[X])^e * a ∈ polyCone) : a ∈ polyCone := by
  intro n
  have h' := (mem_polyCone _).mp h (n+e)
  simpa [Polynomial.coeff_X_pow_mul] using h'

end CiglerPos

noncomputable section
namespace CiglerQ

open OMA.S_mo_328013 CiglerPos

abbrev PR := Polynomial ℚ

def qWeight (a : ℕ) : PR := Polynomial.X ^ a

def sc (m : ℕ) (F : PowerSeries PR) : PR :=
  (-1)^m * PowerSeries.coeff m F

private theorem gauss_above (n k : ℕ) (h : n < k) : qbinom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [qbinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qbinom, ih k (by omega), ih (k+1) (by omega)]
      simp

theorem gauss_diag (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => simp [qbinom]
  | succ n ih =>
    rw [qbinom, ih, gauss_above n (n+1) (by omega)]
    simp

private theorem K_peel (L N : ℕ) (h : L < N) :
    (1 + PowerSeries.C (qWeight L) * PowerSeries.X) *
      kernel qWeight (Finset.Ico L N) =
    kernel qWeight (Finset.Ico (L+1) N) := by
  have hx : Finset.Ico L N = insert L (Finset.Ico (L+1) N) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hx]
  apply kernel_insert_cancel
  simp

private theorem sc_step (L N m : ℕ) (h : L < N) :
    sc (m+1) (kernel qWeight (Finset.Ico L N)) =
      sc (m+1) (kernel qWeight (Finset.Ico (L+1) N)) +
      qWeight L * sc m (kernel qWeight (Finset.Ico L N)) := by
  have hh := congrArg (fun F => PowerSeries.coeff (m+1) F) (K_peel L N h)
  simp only [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul] at hh
  rw [sc, sc, sc, pow_succ, eq_sub_iff_add_eq.mpr hh]
  ring

theorem intervalCoeff (r L m : ℕ) :
    sc m (kernel qWeight (Finset.Ico L (L+r+1))) =
      Polynomial.X ^ (L*m) * qbinom (r+m) m := by
  induction r generalizing L m with
  | zero =>
    rw [show Finset.Ico L (L+0+1) = {L} by
      ext v
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega]
    simp only [kernel, Finset.prod_singleton, sc, geom, PowerSeries.coeff_mk, zero_add,
      gauss_diag, mul_one, ← mul_pow]
    simp [qWeight, pow_mul]
  | succ r ihr =>
    induction m with
    | zero => rw [sc, kernel_coeff_zero]; simp [qbinom]
    | succ m ihm =>
      rw [sc_step L (L+(r+1)+1) m (by omega)]
      rw [show L+(r+1)+1 = (L+1)+r+1 by omega]
      rw [ihr (L+1) (m+1)]
      have hm := ihm
      rw [show L+(r+1)+1 = (L+1)+r+1 by omega] at hm
      rw [hm]
      rw [show (r+1)+(m+1) = (r+m+1)+1 by omega, qbinom]
      simp only [qWeight, Nat.add_mul, Nat.mul_succ, one_mul, pow_add]
      rw [show r+(m+1) = r+m+1 by omega, show r+1+m = r+m+1 by omega]
      ring

def entryUM (u m : ℕ) : PR :=
  qbinom (u + m - 1) m + if m = 0 then 0
    else Polynomial.X ^ (u+m-1) * qbinom (u+m-2) (m-1)

@[simp] theorem entryUM_zero (u : ℕ) : entryUM u 0 = 1 := by simp [entryUM, qbinom]

def upperSeries (L u : ℕ) : PowerSeries PR :=
    kernel qWeight (Finset.Ico L (L+u)) -
      PowerSeries.C (qWeight (L+u)) * PowerSeries.X *
        kernel qWeight (Finset.Ico (L+1) (L+u+1))

def lowerSeries (L u : ℕ) : PowerSeries PR :=
    kernel qWeight (Finset.Ico (L+1) (L+u+1)) -
      PowerSeries.C (qWeight L) * PowerSeries.X * kernel qWeight (Finset.Ico L (L+u))

theorem endpoint_swap (L u : ℕ) (hu : 0 < u) : upperSeries L u = lowerSeries L u := by
  have hL := K_peel L (L+u) (by omega)
  have hR :
      (1 + PowerSeries.C (qWeight (L+u)) * PowerSeries.X) *
        kernel qWeight (Finset.Ico (L+1) (L+u+1)) =
      kernel qWeight (Finset.Ico (L+1) (L+u)) := by
    rw [Nat.Ico_succ_right_eq_insert_Ico (show L+1 ≤ L+u by omega)]
    apply kernel_insert_cancel
    simp
  rw [add_mul, one_mul] at hL hR
  unfold upperSeries lowerSeries
  exact sub_eq_sub_iff_add_eq_add.mpr (hL.trans hR.symm)

theorem upper_coeff (L u m : ℕ) (hu : 0 < u) :
    sc m (upperSeries L u) = Polynomial.X ^ (L*m) * entryUM u m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  cases m with
  | zero =>
    simp only [sc, upperSeries, map_sub, pow_zero, one_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, kernel_coeff_zero, mul_zero, sub_zero, entryUM_zero]
  | succ m =>
    change sc (m+1) (upperSeries L (r+1)) = _
    have hh : sc (m+1) (upperSeries L (r+1)) =
        sc (m+1) (kernel qWeight (Finset.Ico L (L+(r+1)))) +
        qWeight (L+(r+1)) *
          sc m (kernel qWeight (Finset.Ico (L+1) (L+(r+1)+1))) := by
      simp only [sc, upperSeries, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, pow_succ]
      ring
    rw [hh, show L+(r+1) = L+r+1 by omega, intervalCoeff r L (m+1)]
    rw [show L+r+1+1 = (L+1)+r+1 by omega, intervalCoeff r (L+1) m]
    simp only [entryUM, Nat.succ_ne_zero, if_false, qWeight]
    rw [show r+1+(m+1)-1 = r+(m+1) by omega, show r+1+(m+1)-2 = r+m by omega,
      show m+1-1 = m by omega]
    have hhpow : (Polynomial.X : PR) ^ (L+r+1) *
        Polynomial.X ^ ((L+1)*m) =
      Polynomial.X ^ (L*(m+1)) * Polynomial.X ^ (r+(m+1)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      simp only [Nat.add_mul, Nat.mul_succ, one_mul]
      omega
    rw [← mul_assoc, hhpow, mul_assoc]
    ring


theorem lower_coeff (L u m : ℕ) (hu : 0 < u) :
    sc m (lowerSeries L u) = Polynomial.X ^ (L*m) * entryUM u m :=
  (congrArg (sc m) (endpoint_swap L u hu)).symm.trans (upper_coeff L u m hu)

end CiglerQ

namespace CiglerPos

open CiglerQ

noncomputable def entryMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  Matrix.of fun i j => if j.val ≤ i.val+1 then entryUM (2*j.val+k) (i.val+1-j.val) else 0

theorem entryMatrix_support (n k : ℕ) (i j : Fin n) (h : i.val+1 < j.val) :
    entryMatrix n k i j = 0 := by simp [entryMatrix,not_le.mpr h]

theorem upper_minor_pos (n k : ℕ) (hk : 1 ≤ k) :
    (entryMatrix n k).det ∈ polyCone := by
  let A : ℕ → Finset ℕ := fun j => Finset.Ico 0 (2*j+k)
  let C : ℕ → Finset ℕ := fun j => Finset.Ico 1 (2*j+k+1)
  let u : ℕ → PR := fun j => qWeight (2*j+k)
  apply positive_minor polyCone A C qWeight u n (fun j m => entryUM (2*j+k) m)
  · intro a b hab x hx
    simp only [A,Finset.mem_Ico] at *
    omega
  · intro j x hx
    simp only [A,C,Finset.mem_Ico] at *
    omega
  · exact X_pow_mem_polyCone
  · intro j; exact X_pow_mem_polyCone _
  · intro j _; simp
  · intro j hj m
    simpa only [sc, upperSeries, Nat.zero_add, Nat.zero_mul, pow_zero, one_mul] using
      upper_coeff 0 (2*j+k) m (by omega)

private def L (n j : ℕ) := 2*(n-j)
private def loA (n k : ℕ) (j : ℕ) : Finset ℕ := Finset.Ico ((2*n+1)-2*j) (2*n+k+1)
private def loC (n k : ℕ) (j : ℕ) : Finset ℕ := Finset.Ico (2*n-2*j) (2*n+k)

theorem lower_minor_pos (n k : ℕ) (hk : 1 ≤ k) :
    (Matrix.of fun i j : Fin n => (Polynomial.X : PR)^((2*(n-j.val))*(i.val+1-j.val)) *
      entryMatrix n k i j).det ∈ polyCone := by
  let F : ℕ → ℕ → PR := fun j m => Polynomial.X ^ (L n j*m) * entryUM (2*j+k) m
  have mat : (Matrix.of fun i j : Fin n => (Polynomial.X : PR)^((2*(n-j.val))*(i.val+1-j.val)) *
      entryMatrix n k i j) = Matrix.of fun i j : Fin n =>
      if j.val ≤ i.val+1 then F j.val (i.val+1-j.val) else 0 := by
    apply Matrix.ext
    intro i j
    by_cases h : j.val ≤ i.val+1 <;> simp [F,L,entryMatrix,h]
  rw [mat]
  apply positive_minor polyCone (loA n k) (loC n k) qWeight (fun j => qWeight (L n j)) n F
  · intro a b hab x hx
    simp only [loA,Finset.mem_Ico] at *
    omega
  · intro j x hx
    simp only [loA,loC,Finset.mem_Ico] at *
    omega
  · exact X_pow_mem_polyCone
  · intro j; exact X_pow_mem_polyCone _
  · intro j _; simp [F]
  · intro j hj m
    have hA : loA n k j = Finset.Ico (L n j+1) (L n j+(2*j+k)+1) := by
      unfold loA L
      congr 1 <;> omega
    have hC : loC n k j = Finset.Ico (L n j) (L n j+(2*j+k)) := by
      unfold loC L
      congr 1 <;> omega
    simpa only [F,sc,lowerSeries,hA,hC] using lower_coeff (L n j) (2*j+k) m (by omega)

end CiglerPos

noncomputable section
namespace CiglerQ

open Polynomial OMA.S_mo_328013

private theorem qint_succ (n : ℕ) :
    qint (n+1) = qint n + X ^ n := by
  unfold qint
  rw [Finset.sum_range_succ]

private theorem qint_add (a b : ℕ) :
    qint (a+b) = qint a + X^a * qint b := by
  induction b with
  | zero => simp [qint]
  | succ b ih =>
    rw [Nat.add_succ, qint_succ, ih, qint_succ, pow_add]
    ring

private theorem qint_ne (n : ℕ) (hn : 0 < n) : qint n ≠ 0 := by
  have h : (qint n).coeff 0 = 1 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    induction r with
    | zero => simp [qint]
    | succ r ih =>
      rw [qint_succ, coeff_add, ih (by omega), coeff_X_pow]
      simp
  intro hz
  rw [hz, coeff_zero] at h
  exact zero_ne_one h

private def qfact : ℕ → PR
  | 0 => 1
  | n+1 => qfact n * qint (n+1)

private theorem qfact_ne (n : ℕ) : qfact n ≠ 0 := by
  induction n with
  | zero => simp [qfact]
  | succ n ih => exact mul_ne_zero ih (qint_ne _ (by omega))

private theorem gauss_factor (m d : ℕ) :
    qbinom (m+d) m * qfact m * qfact d = qfact (m+d) := by
  induction m generalizing d with
  | zero => simp [qbinom, qfact]
  | succ m ihm =>
    induction d with
    | zero => simp [gauss_diag, qfact]
    | succ d ihd =>
      rw [show m+1+(d+1) = (m+(d+1))+1 by omega, qbinom]
      have hs : qbinom (m+(d+1)) (m+1) * qfact (m+1) * qfact d =
          qfact (m+(d+1)) := by
        simpa only [show m+1+d = m+(d+1) by omega] using ihd
      calc
        _ = (qbinom (m+(d+1)) m * qfact m * qfact (d+1)) * qint (m+1)
            + X^(m+1) *
              (qbinom (m+(d+1)) (m+1) * qfact (m+1) * qfact d) * qint (d+1) := by
          have hM : qfact (m+1) = qfact m * qint (m+1) := rfl
          have hD : qfact (d+1) = qfact d * qint (d+1) := rfl
          rw [hM, hD]
          ring
        _ = qfact (m+(d+1)) * (qint (m+1) + X^(m+1) * qint (d+1)) := by
          rw [ihm (d+1), hs]
          ring
        _ = _ := by
          rw [← qint_add, show m+1+(d+1) = (m+(d+1))+1 by omega]
          rfl

private theorem gauss_qint_mul (m d : ℕ) :
    qint (m+1) * qbinom (m+1+d) (m+1) =
      qint (m+1+d) * qbinom (m+d) m := by
  apply mul_right_cancel₀ (mul_ne_zero (qfact_ne m) (qfact_ne d))
  calc
    _ = qbinom (m+1+d) (m+1) * qfact (m+1) * qfact d := by
      rw [show qfact (m+1) = qfact m * qint (m+1) by rfl]
      ring
    _ = qfact (m+1+d) := gauss_factor (m+1) d
    _ = qfact (m+d) * qint (m+1+d) := by
      rw [show m+1+d = (m+d)+1 by omega]
      rfl
    _ = _ := by
      rw [← gauss_factor m d]
      ring

private theorem gauss_entry (u m : ℕ) (hu : 0 < u) :
    qint (u+2*m-1) * qbinom (u+m-1) m = qint (u+m-1) * entryUM u m := by
  cases m with
  | zero => simp [qbinom]
  | succ m =>
    have hh : qint (m+1) * qbinom (u+(m+1)-1) (m+1) =
        qint (u+(m+1)-1) * qbinom (u+(m+1)-2) m := by
      simpa only [show m+1+(u-1) = u+(m+1)-1 by omega,
        show m+(u-1) = u+(m+1)-2 by omega] using gauss_qint_mul m (u-1)
    rw [show u+2*(m+1)-1 = (u+(m+1)-1)+(m+1) by omega, qint_add]
    simp only [entryUM, Nat.succ_ne_zero, if_false, show m+1-1 = m by omega]
    linear_combination (X : PR) ^ (u+(m+1)-1) * hh

def entryPolynomial (k i j : ℕ) : PR :=
  if j ≤ i+1 then entryUM (2*j+k) (i+1-j) else 0

theorem entry_eq_polynomial (k r i j : ℕ) (hk : 1 ≤ k) :
    entry k r i j = algebraMap PR (RatFunc ℚ)
      (X ^ (r * choose2 ((i : ℤ)-j)) * entryPolynomial k i j) := by
  let f : PR →+* RatFunc ℚ := algebraMap PR (RatFunc ℚ)
  have hnz : f (qint (i+j+k)) ≠ 0 := by
    exact fun h => qint_ne (i+j+k) (by omega)
      (RatFunc.algebraMap_injective ℚ (h.trans (map_zero f).symm))
  by_cases h : j ≤ i+1
  · have hi : ((i : ℤ) - j + 1).toNat = i+1-j := by omega
    have hnon : ¬ ((i:ℤ)-j+1 < 0) := by omega
    rw [entry, qbinomZ, if_neg hnon, hi, entryPolynomial, if_pos h]
    change f _ / f (qint (i+j+k)) = f _
    apply (div_eq_iff hnz).2
    rw [← map_mul]
    apply congrArg f
    have hN : i+j+k = 2*j+k+(i+1-j)-1 := by omega
    have hL : 2*i+k+1 = 2*j+k+2*(i+1-j)-1 := by omega
    rw [mul_assoc, hL, hN, gauss_entry _ _ (by omega)]
    ring
  · have hneg : (i:ℤ)-j+1 < 0 := by omega
    simp [entry, qbinomZ, hneg, entryPolynomial, h]

end CiglerQ

namespace CiglerPos

open Polynomial CiglerQ OMA.S_mo_328013

private noncomputable def polyMatrix (n k r : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j => X^(r*choose2 ((i.val:ℤ)-j.val)) * entryMatrix n k i j

private theorem b_eq_poly (n k r : ℕ) (hk : 1 ≤ k) :
    b n k r = algebraMap ℚ[X] (RatFunc ℚ) (polyMatrix n k r).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact entry_eq_polynomial k r i.val j.val hk

theorem full_solution :
    ∀ n k : ℕ, 1 ≤ k →
      (∃ P : ℚ[X], (∀ t, 0 ≤ P.coeff t) ∧ b n k 0 = algebraMap ℚ[X] (RatFunc ℚ) P) ∧
      (∃ P : ℚ[X], (∀ t, 0 ≤ P.coeff t) ∧ b n k 2 = algebraMap ℚ[X] (RatFunc ℚ) P) := by
  intro n k hk
  constructor
  · refine ⟨(polyMatrix n k 0).det, ?_, b_eq_poly n k 0 hk⟩
    have hz : polyMatrix n k 0 = entryMatrix n k := by
      apply Matrix.ext; intro i j
      simp [polyMatrix]
    rw [hz]
    exact upper_minor_pos n k hk
  · refine ⟨(polyMatrix n k 2).det, ?_, b_eq_poly n k 2 hk⟩
    apply mem_of_X_pow_mul (n*(n+1))
    have h := lower_minor_pos n k hk
    rw [translated_det n (entryMatrix n k) (entryMatrix_support n k)] at h
    exact h

end CiglerPos

theorem OMA.solution : type_of% @OMA.S_mo_328013.main :=
  CiglerPos.full_solution
