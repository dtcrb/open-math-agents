import OMAStatements.S_mo_442178
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity


/-! A finite-coordinate obstruction to a Hamming threshold representation of a biclique. -/

open BigOperators Finset

namespace HammingBicliques

private def bitN (x : Bool) : ℕ := if x then 1 else 0

private def mismatch (x y : Bool) : ℕ := if x = y then 0 else 1

private noncomputable def bit (x : Bool) : ℝ := (bitN x : ℝ)

private theorem mismatch_formula (x y : Bool) :
    (mismatch x y : ℝ) = bit x + bit y - 2 * bit x * bit y := by
  cases x <;> cases y <;> norm_num [mismatch, bit, bitN]

private theorem distSum {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    hammingDist x y = ∑ u, mismatch (x u) (y u) := by
  simp only [hammingDist, mismatch, Finset.card_filter, ne_eq]
  congr 1
  funext u
  split <;> simp_all

private theorem coordSum {α β : Type*} [Fintype α] [Fintype β] (x : α → Bool)
    (y : β → Bool) :
    ∑ i, ∑ j, (mismatch (x i) (y j) : ℝ) =
      (Fintype.card β : ℝ) * (∑ i, bit (x i)) +
      (Fintype.card α : ℝ) * (∑ j, bit (y j)) -
      2 * (∑ i, bit (x i)) * (∑ j, bit (y j)) := by
  simp only [mismatch_formula, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul]

private theorem doubleDist {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (a : α → ι → Bool) (b : β → ι → Bool) :
    ∑ i, ∑ j, (hammingDist (a i) (b j) : ℝ) =
      ∑ u, ∑ i, ∑ j, (mismatch (a i u) (b j u) : ℝ) := by
  simp_rw [distSum, Nat.cast_sum]
  calc
    (∑ i, ∑ j, ∑ u, (mismatch (a i u) (b j u) : ℝ)) =
        ∑ i, ∑ u, ∑ j, (mismatch (a i u) (b j u) : ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := sum_comm

/-- Weighted aggregate distance between the two sides dominates the within-side distances. -/
private theorem distanceBalance {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (a : α → ι → Bool) (b : β → ι → Bool) :
    (Fintype.card β : ℝ)^2 * (∑ i, ∑ j, (hammingDist (a i) (a j) : ℝ)) +
    (Fintype.card α : ℝ)^2 * (∑ i, ∑ j, (hammingDist (b i) (b j) : ℝ)) ≤
    2 * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) *
      (∑ i, ∑ j, (hammingDist (a i) (b j) : ℝ)) := by
  simp only [doubleDist]
  simp only [Finset.mul_sum (univ : Finset ι), ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro u _
  simp only [coordSum]
  let p : ℝ := Fintype.card α
  let q : ℝ := Fintype.card β
  let A : ℝ := ∑ i, bit (a i u)
  let B : ℝ := ∑ i, bit (b i u)
  change q^2 * (p * A + p * A - 2 * A * A) +
      p^2 * (q * B + q * B - 2 * B * B) ≤
    (2*p*q) * (q*A + p*B - 2*A*B)
  nlinarith only [sq_nonneg (q*A - p*B)]

/-- Plotkin bound for a binary code, counting ordered pairs. -/
private theorem plotkinBound {α ι : Type*} [Fintype α] [Fintype ι]
    (a : α → ι → Bool) :
    (2 : ℝ) * (∑ i, ∑ j, (hammingDist (a i) (a j) : ℝ)) ≤
      (Fintype.card ι : ℝ) * (Fintype.card α : ℝ)^2 := by
  rw [doubleDist, Finset.mul_sum]
  have hs : (Fintype.card ι : ℝ) * (Fintype.card α : ℝ)^2 =
      ∑ _ : ι, (Fintype.card α : ℝ)^2 := by simp
  rw [hs]
  apply Finset.sum_le_sum
  intro u _
  rw [coordSum]
  let p : ℝ := Fintype.card α
  let A : ℝ := ∑ i, bit (a i u)
  change 2 * (p*A + p*A - 2*A*A) ≤ p^2
  nlinarith only [sq_nonneg (p - 2*A)]

private theorem withinLower {m : ℕ} {ι : Type*} [Fintype ι] (a : Fin m → ι → Bool)
    (r : ℕ) (h : ∀ i j, i ≠ j → r ≤ hammingDist (a i) (a j)) :
    (m : ℝ) * ((m : ℝ) - 1) * (r : ℝ) ≤
      ∑ i, ∑ j, (hammingDist (a i) (a j) : ℝ) := by
  have oneRow (i : Fin m) :
      ((m : ℝ) - 1) * (r : ℝ) ≤ ∑ j, (hammingDist (a i) (a j) : ℝ) := by
    calc
      ((m : ℝ) - 1) * (r : ℝ) =
          ∑ j : Fin m, ((r : ℝ) - if i = j then (r : ℝ) else 0) := by
        simp [sum_sub_distrib, sub_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases e : i = j
        · simp [e]
        · simpa [e] using (Nat.cast_le.mpr (h i j e) :
            (r : ℝ) ≤ (hammingDist (a i) (a j) : ℝ))
  calc
    (m : ℝ) * ((m : ℝ) - 1) * (r : ℝ) =
        ∑ _ : Fin m, ((m : ℝ)-1) * (r : ℝ) := by simp [mul_assoc]
    _ ≤ _ := sum_le_sum fun i _ => oneRow i

private theorem crossUpper {m n : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ι → Bool) (b : Fin n → ι → Bool)
    (s : ℕ) (h : ∀ i j, hammingDist (a i) (b j) ≤ s) :
    (∑ i, ∑ j, (hammingDist (a i) (b j) : ℝ)) ≤ (m : ℝ)*(n : ℝ)*(s : ℝ) := by
  calc
    (∑ i, ∑ j, (hammingDist (a i) (b j) : ℝ)) ≤
        ∑ _ : Fin m, ∑ _ : Fin n, (s : ℝ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.cast_le.mpr (h i j)
    _ = _ := by simp [mul_assoc]

private theorem separationBound {m : ℕ} {ι : Type*} [Fintype ι] (hm : 0 < m)
    (a : Fin m → ι → Bool) (b : Fin (m+1) → ι → Bool) (r s : ℕ)
    (ha : ∀ i j, i ≠ j → r ≤ hammingDist (a i) (a j))
    (hb : ∀ i j, i ≠ j → r ≤ hammingDist (b i) (b j))
    (hab : ∀ i j, hammingDist (a i) (b j) ≤ s) :
    (2 * (m : ℝ)^2 - 1) * (r : ℝ) ≤ 2 * (m : ℝ) * ((m : ℝ)+1) * (s : ℝ) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  set M : ℝ := (m : ℝ) with hMdef
  have hM : 0 < M := hmR
  have hM1 : 0 < M+1 := by linarith
  have hfactor : 0 < M*(M+1) := mul_pos hM hM1
  have ha' := mul_le_mul_of_nonneg_left (withinLower a r ha) (sq_nonneg ((m+1 : ℕ) : ℝ))
  have hb' := mul_le_mul_of_nonneg_left (withinLower b r hb) (sq_nonneg (m : ℝ))
  have hbip := distanceBalance a b
  have hc := mul_le_mul_of_nonneg_left (crossUpper a b s hab) (show 0 ≤ 2*M*(M+1) by positivity)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← hMdef] at ha' hb' hbip hc
  apply le_of_mul_le_mul_left ?_ hfactor
  calc
    M*(M+1) * ((2*M^2 - 1)*(r : ℝ)) =
        (M+1)^2 * (M * (M-1) * (r : ℝ)) + M^2 * ((M+1) * (M+1-1) * (r : ℝ)) := by ring
    _ ≤ _ := add_le_add ha' hb'
    _ ≤ _ := hbip
    _ ≤ _ := hc
    _ = _ := by ring


private def weight {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  ∑ u, bitN (x u)

private def parityExtension {ι : Type*} [Fintype ι] (x : ι → Bool) : Option ι → Bool
  | none => decide (weight x % 2 = 1)
  | some u => x u

/-- The extra coordinate makes all distances even, increasing each odd distance by exactly one. -/
private theorem parityExtension_dist {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    hammingDist (parityExtension x) (parityExtension y) =
      hammingDist x y + hammingDist x y % 2 := by
  have ht (u : ι) : mismatch (x u) (y u) + 2 * (bitN (x u) * bitN (y u)) =
      bitN (x u) + bitN (y u) := by
    generalize x u = a, y u = b
    cases a <;> cases b <;> decide
  have huv := sum_congr (s₁ := (univ : Finset ι)) rfl (fun u _ => ht u)
  simp only [sum_add_distrib, ← mul_sum, ← distSum] at huv
  change hammingDist x y + 2 * (∑ u, bitN (x u) * bitN (y u)) = weight x + weight y at huv
  have hm : hammingDist x y % 2 = (weight x + weight y) % 2 := by omega
  rw [distSum, Fintype.sum_option]
  change mismatch (decide (weight x % 2 = 1)) (decide (weight y % 2 = 1)) +
      (∑ u, mismatch (x u) (y u)) = _
  rw [← distSum, hm]
  unfold mismatch
  by_cases hx : weight x % 2 = 1 <;> by_cases hy : weight y % 2 = 1 <;>
    simp [hx, hy] <;> omega

/-- The (K_{m,m+1}) obstruction for every even (mge 2). -/
theorem noShortBiclique {m d k : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0) (hd : d ≤ m + (m+1))
    (a : Fin m → Fin d → Bool) (b : Fin (m+1) → Fin d → Bool)
    (ha : ∀ i j, i ≠ j → k < hammingDist (a i) (a j))
    (hb : ∀ i j, i ≠ j → k < hammingDist (b i) (b j))
    (hab : ∀ i j, hammingDist (a i) (b j) ≤ k) : False := by
  have ha' : ∀ i j, i ≠ j → k+1 ≤ hammingDist (a i) (a j) := ha
  have hb' : ∀ i j, i ≠ j → k+1 ≤ hammingDist (b i) (b j) := hb
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (d : ℝ) ≤ 2*(m : ℝ)+1 := by exact_mod_cast (show d ≤ 2*m+1 by omega)
  set M : ℝ := (m : ℝ) with hMdef
  have hM1 : 0 < M+1 := by linarith
  have h_sep := separationBound (by omega : 0 < m) a b (k+1) k ha' hb' hab
  simp only [Nat.cast_add, Nat.cast_one, ← hMdef] at h_sep
  have h_low : m ≤ k := by
    by_contra! h
    have hR : (k : ℝ)+1 ≤ M := by
      rw [hMdef]
      exact_mod_cast (show k+1 ≤ m by omega)
    have hp := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*M+1 by linarith)
    nlinarith only [h_sep, hp, hmR]
  have h_plot := plotkinBound b
  have h_B := mul_le_mul_of_nonneg_left (withinLower b (k+1) hb') (by norm_num : (0 : ℝ) ≤ 2)
  have h_dim := mul_le_mul_of_nonneg_right hdR (sq_nonneg (M+1))
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← hMdef] at h_plot h_B
  have h_upperR : 2*M*((k : ℝ)+1) ≤ (2*M+1)*(M+1) := by
    apply le_of_mul_le_mul_left ?_ hM1
    calc
      (M+1)*(2*M*((k : ℝ)+1)) = 2*((M+1)*(M+1-1)*((k : ℝ)+1)) := by ring
      _ ≤ _ := h_B
      _ ≤ _ := h_plot
      _ ≤ _ := h_dim
      _ = _ := by ring
  have h_high : k ≤ m := by
    by_contra! h
    have hR : M+2 ≤ (k : ℝ)+1 := by
      rw [hMdef]
      exact_mod_cast (show m+2 ≤ k+1 by omega)
    have hp := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*M by linarith)
    nlinarith only [h_upperR, hp, hmR]
  have heq : k = m := le_antisymm h_high h_low
  subst k
  let A := fun i => parityExtension (a i)
  let B := fun j => parityExtension (b j)
  have hA : ∀ i j, i ≠ j → m+2 ≤ hammingDist (A i) (A j) := by
    intro i j hij
    have h := ha i j hij
    change m+2 ≤ hammingDist (parityExtension (a i)) (parityExtension (a j))
    rw [parityExtension_dist]
    omega
  have hB : ∀ i j, i ≠ j → m+2 ≤ hammingDist (B i) (B j) := by
    intro i j hij
    have h := hb i j hij
    change m+2 ≤ hammingDist (parityExtension (b i)) (parityExtension (b j))
    rw [parityExtension_dist]
    omega
  have hAB : ∀ i j, hammingDist (A i) (B j) ≤ m := by
    intro i j
    have h := hab i j
    change hammingDist (parityExtension (a i)) (parityExtension (b j)) ≤ m
    rw [parityExtension_dist]
    omega
  have h_contra := separationBound (by omega : 0 < m) A B (m+2) m hA hB hAB
  simp only [Nat.cast_add, Nat.cast_ofNat, ← hMdef] at h_contra
  have h_sq : 2*M ≤ M^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-2 by linarith)]
  nlinarith only [h_contra, h_sq, hmR]

/-- A complete bipartite graph with part sizes (m) and (m+1). -/
def splitGraph (m : ℕ) : SimpleGraph (Fin (m + (m+1))) where
  Adj i j := (i.val < m) ≠ (j.val < m)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem splitGraphObstruction {m d k : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0)
    (hd : d ≤ m + (m+1)) (f : Fin (m + (m+1)) → Fin d → Bool)
    (hf : ∀ i j, i ≠ j → ((splitGraph m).Adj i j ↔ hammingDist (f i) (f j) ≤ k)) : False := by
  let left : Fin m → Fin (m + (m+1)) := Fin.castAdd (m+1)
  let right : Fin (m+1) → Fin (m + (m+1)) := Fin.natAdd m
  have hleft (i : Fin m) : (left i).val < m := i.isLt
  have hright (j : Fin (m+1)) : ¬ (right j).val < m := by
    change ¬ m+j.val < m
    omega
  apply noShortBiclique hm he hd (fun i => f (left i)) (fun j => f (right j))
  · intro i j hij
    have he : left i ≠ left j := by
      intro h
      apply hij
      apply Fin.ext
      have hh := congrArg (fun u : Fin (m + (m+1)) => u.val) h
      exact hh
    apply Nat.lt_of_not_ge
    have h' := (hf (left i) (left j) he).mpr
    simpa [splitGraph, hleft i, hleft j] using h'
  · intro i j hij
    have he : right i ≠ right j := by
      intro h
      apply hij
      apply Fin.ext
      have hv : m+i.val = m+j.val := congrArg (fun u : Fin (m + (m+1)) => u.val) h
      omega
    apply Nat.lt_of_not_ge
    have h' := (hf (right i) (right j) he).mpr
    simpa [splitGraph, hright i, hright j] using h'
  · intro i j
    have he : left i ≠ right j := by
      intro h
      exact hright j (h ▸ hleft i)
    exact (hf (left i) (right j) he).mp (by simp [splitGraph, hleft i, hright j])

end HammingBicliques

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442178.main) := by
  rintro ⟨n₀, h⟩
  let m := 2 * (n₀ + 1)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have he : m % 2 = 0 := by dsimp [m]; omega
  have hsize : n₀ ≤ m + (m+1) := by dsimp [m]; omega
  obtain ⟨d, k, _, _, hd, f, _, hf⟩ := h (m + (m+1)) hsize (HammingBicliques.splitGraph m)
  exact HammingBicliques.splitGraphObstruction hm he hd f hf
