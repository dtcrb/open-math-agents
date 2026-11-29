import OMAStatements.S_mo_425639

/-!
# Reality of the central convolution quadrics

For the real and imaginary parts form the two real symmetric convolution matrices.
They commute. The off-diagonal equations and Frobenius pairing give a nonnegative
sum detecting the imaginary part, while expansion in cyclic edge determinants
proves the opposite sign.

Source: Peter Mueller, MathOverflow question 425639.
-/

namespace CentralReality
open Finset Matrix
variable {I : Type*} [Fintype I]
private def bi (f : I → I → ℝ) : ℝ := ∑ i, ∑ j, f i j
private def tri (f : I → I → I → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, f i j k
private lemma rotate (f : I → I → I → ℝ) :
    tri (fun i j k => f j k i) = tri f := by
  unfold tri
  calc
    _ = ∑ j, ∑ i, ∑ k, f j k i := Finset.sum_comm
    _ = _ := by congr 1; funext j; exact Finset.sum_comm
private lemma tri_add (f h : I → I → I → ℝ) :
    tri (fun i j k => f i j k + h i j k) = tri f + tri h := by
  simp [tri, sum_add_distrib]
private lemma tri_mul (r : ℝ) (f : I → I → I → ℝ) :
    tri (fun i j k => r * f i j k) = r * tri f := by
  simp [tri, mul_sum]
private lemma tri_nonneg {f : I → I → I → ℝ} (h : ∀ i j k, 0 ≤ f i j k) :
    0 ≤ tri f := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => h i j k
/-- Summing the square of the cyclic sum bounds the cross term. -/
private lemma triangle_bound (f : I → I → I → ℝ) :
    0 ≤ tri (fun i j k => (f i j k)^2) + 2 * tri (fun i j k => f i j k * f k i j) := by
  let s := fun i j k => (f i j k)^2
  let d := fun i j k => f i j k * f k i j
  have e : tri (fun i j k => (f i j k + f j k i + f k i j)^2) =
      (tri s + tri (fun i j k => s j k i) + tri (fun i j k => s k i j)) +
      2 * (tri d + tri (fun i j k => d j k i) + tri (fun i j k => d k i j)) := by
    simp only [← tri_add, ← tri_mul]
    congr 1; funext i j k; dsimp [s,d]; ring
  have rs := rotate s
  have rss := rotate (fun i j k => s j k i)
  have rd := rotate d
  have rdd := rotate (fun i j k => d j k i)
  have nn := tri_nonneg (fun i j k => sq_nonneg (f i j k + f j k i + f k i j))
  change 0 ≤ tri s + 2 * tri d
  linarith
private lemma bi_add (f h : I → I → ℝ) :
    bi (fun i j => f i j + h i j) = bi f + bi h := by simp [bi, sum_add_distrib]
private lemma bi_sub (f h : I → I → ℝ) :
    bi (fun i j => f i j - h i j) = bi f - bi h := by simp [bi, sum_sub_distrib]
private def fp (A B : Matrix I I ℝ) := bi (fun i j => A i j * B i j)
private lemma fp_trace (A B : Matrix I I ℝ) (h : B.transpose = B) :
    fp A B = (A * B).trace := by
  have hs (i j : I) : B i j = B j i := congrFun (congrFun h j) i
  unfold fp bi Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  congr 1; funext i; congr 1; funext j; rw [hs i j]
/-- The fourth-order matrix-product terms cancel by commutation and symmetry. -/
private lemma prod_cancel (A B : Matrix I I ℝ) (ha : A.transpose = A)
    (hb : B.transpose = B) (hc : A * B = B * A) :
    fp (A*A) (B*B) = fp (A*B) (A*B) := by
  have hb2 : (B*B).transpose = B*B := by rw [Matrix.transpose_mul,hb]
  have hab : (A*B).transpose = A*B := by rw [Matrix.transpose_mul,ha,hb,←hc]
  rw [fp_trace _ _ hb2,fp_trace _ _ hab]
  congr 1
  calc (A*A)*(B*B) = A*(A*B)*B := by simp only [Matrix.mul_assoc]
       _ = A*(B*A)*B := by rw [hc]
       _ = (A*B)*(A*B) := by simp only [Matrix.mul_assoc]
private lemma prod_pair (A B : Matrix I I ℝ) (hb : B.transpose = B) :
    fp A (B*B) = fp (A*B) B := by
  have hb2 : (B*B).transpose = B*B := by rw [Matrix.transpose_mul,hb]
  rw [fp_trace _ _ hb2,fp_trace _ _ hb,Matrix.mul_assoc]
private def aug (A B : Matrix I I ℝ) (i j : I) : ℝ := (A*B) i j + A i j * B i j
private def wedge (A B : Matrix I I ℝ) (i j k : I) : ℝ :=
  A i j * B j k - B i j * A j k
private lemma wedge_gram (a b : I → ℝ) :
    (∑ i, ∑ k, (a i*b k-b i*a k)^2) =
    2*((∑ i, (a i)^2)*(∑ i,(b i)^2)-(∑ i, a i*b i)^2) := by
  calc _ = (∑ i, (a i)^2)*(∑ i,(b i)^2) + (∑ i, (b i)^2)*(∑ i,(a i)^2) -
           2 * ((∑ i, a i * b i)*(∑ i, a i * b i)) := by
             simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
             congr 1; funext i; congr 1; funext k; ring
       _ = _ := by ring
/-- Removing the output diagonal subtracts a sum of local Gram determinants. -/
private lemma diagonal (A B : Matrix I I ℝ) (ha : ∀ i j, A i j = A j i)
    (hb : ∀ i j, B i j = B j i) (ha0 : ∀ i, A i i = 0) (hb0 : ∀ i, B i i = 0) :
    tri (fun i j k => (wedge A B i j k)^2) =
    2 * ∑ i, (aug A A i i * aug B B i i - (aug A B i i)^2) := by
  unfold tri
  rw [Finset.sum_comm]
  apply Eq.trans _ (Finset.mul_sum ..).symm
  apply Finset.sum_congr rfl; intro j _
  calc
    (∑ i, ∑ k, (wedge A B i j k)^2) =
        ∑ i, ∑ k, (A j i * B j k - B j i * A j k)^2 := by
         congr 1; funext i; congr 1; funext k; unfold wedge; rw [ha i j, hb i j]
    _ = _ := by
      rw [wedge_gram]
      simp only [aug,ha0,hb0,zero_mul,add_zero,Matrix.mul_apply]
      have aa : (∑ i, A j i * A i j) = ∑ i, (A j i)^2 := by
        congr 1; funext i; rw [ha i j]; ring
      have bb : (∑ i, B j i * B i j) = ∑ i, (B j i)^2 := by
        congr 1; funext i; rw [hb i j]; ring
      have ab : (∑ i, A j i * B i j) = ∑ i, A j i * B j i := by
        congr 1; funext i; rw [hb i j]
      rw [aa,bb,ab]
/-- Expanded cross terms: the determinant product records all four monomials. -/
private lemma cross (A B : Matrix I I ℝ)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (hc : A*B = B*A) :
    bi (fun i j => aug A A i j * aug B B i j - (aug A B i j)^2) =
        -tri (fun i j k => wedge A B i j k * wedge A B k i j) := by
  have hc' (i j : I) : (A*B) i j = (B*A) i j := congrFun (congrFun hc i) j
  have ha' : A.transpose = A := by ext i j; exact ha j i
  have hb' : B.transpose = B := by ext i j; exact hb j i
  have point (i j : I) :
      aug A A i j * aug B B i j - (aug A B i j)^2 =
      ((A*A) i j * (B*B) i j - (A*B) i j * (A*B) i j) -
      ∑ k, wedge A B i j k * wedge A B k i j := by
    have e : (∑ k, wedge A B i j k * wedge A B k i j) =
        (A i j * B i j) * (A*B) i j + (A i j * B i j) * (B*A) i j -
        (A i j)^2 * (B*B) i j - (B i j)^2 * (A*A) i j := by
      simp only [Matrix.mul_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      congr 1; funext k; unfold wedge
      rw [ha k i,hb k i,ha j k,hb j k]
      ring
    rw [e, ← hc' i j]
    unfold aug
    ring
  simp_rw [point]
  rw [bi_sub,bi_sub]
  change fp (A*A) (B*B) - fp (A*B) (A*B) - _ = _
  rw [prod_cancel A B ha' hb' hc,sub_self,zero_sub]; rfl
private lemma pairing (A B : Matrix I I ℝ) (hb : ∀ i j, B i j = B j i) :
    bi (fun i j => A i j * aug B B i j) = bi (fun i j => aug A B i j * B i j) := by
  have hb' : B.transpose = B := by ext i j; exact hb j i
  have left (i j : I) : A i j * aug B B i j =
      A i j*(B*B) i j + (A i j * B i j) * B i j := by unfold aug; ring
  have right (i j : I) : aug A B i j * B i j =
      (A*B) i j * B i j + (A i j * B i j) * B i j := by unfold aug; ring
  simp_rw [left,right]; rw [bi_add,bi_add]
  exact congrArg (· + _) (prod_pair A B hb')

variable [DecidableEq I]

/-- The matrix form of the result: a nonzero imaginary part would give opposite
signs for the same sum. Centrality will only be needed to obtain commutation. -/
theorem matrixReal (A B : Matrix I I ℝ)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (ha0 : ∀ i, A i i = 0) (hb0 : ∀ i, B i i = 0) (hc : A * B = B * A)
    (hre : ∀ i j, i ≠ j →
      ((A*A) i j + (A i j)^2) - ((B*B) i j + (B i j)^2) = A i j)
    (him : ∀ i j, i ≠ j → 2 * ((A*B) i j + A i j * B i j) = B i j) :
    ∀ i j, B i j = 0 := by
  let s := fun i j => aug A A i j * aug B B i j - (aug A B i j)^2
  have diagSum : bi (fun i j => if i = j then s i i else 0) = ∑ i, s i i := by simp [bi]
  have point (i j : I) : (B i j)^2 / 4 ≤
       s i j - A i j * aug B B i j + aug A B i j * B i j -
       (if i = j then s i i else 0) := by
    by_cases h : i = j
    · subst j; simp [ha0,hb0]
    · rw [if_neg h,sub_zero]
      have h1 : aug A A i j - aug B B i j = A i j := by
        simpa only [aug, pow_two] using hre i j h
      have h2 : 2 * aug A B i j = B i j := him i j h
      dsimp only [s]
      rw [← h1, ← h2]
      nlinarith [sq_nonneg (aug B B i j)]
  have total := Finset.sum_le_sum (s := univ) (fun i _ =>
    Finset.sum_le_sum (s := univ) (fun j _ => point i j))
  change bi (fun i j => (B i j)^2/4) ≤ bi _ at total
  rw [bi_sub,bi_add,bi_sub,diagSum,pairing A B hb] at total
  have c := cross A B ha hb hc
  change bi s = _ at c
  have dg := diagonal A B ha hb ha0 hb0
  change _ = 2 * ∑ i, s i i at dg
  have tr := triangle_bound (wedge A B)
  have low : bi (fun i j => (B i j)^2/4) ≤ 0 := by linarith
  intro i j
  have hrow (i : I) : 0 ≤ ∑ j, (B i j)^2 / 4 := sum_nonneg fun j _ => by positivity
  have hh : (B i j)^2/4 ≤ bi (fun i j => (B i j)^2/4) :=
    (single_le_sum (f := fun k => (B i k)^2/4) (fun k _ => by positivity) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ j, (B k j)^2/4) (fun k _ => hrow k) (mem_univ i))
  nlinarith [sq_nonneg (B i j)]

end CentralReality

namespace CentralReality
open Finset Matrix OMA.S_mo_425639

private def convolutionMatrix {G : Type} [Group G] {R : Type} (f : G → R) : Matrix G G R :=
  fun i j => f (i⁻¹*j)

private lemma matrix_convolution {G R : Type} [Group G] [Fintype G] [Semiring R]
    (f h : G → R) (i j : G) :
    (convolutionMatrix f * convolutionMatrix h) i j =
      ∑ u, f u * h (u⁻¹*(i⁻¹*j)) := by
  rw [Matrix.mul_apply]
  have he := Equiv.sum_comp (Equiv.mulLeft i) (fun k : G => f (i⁻¹*k) * h (k⁻¹*j))
  simpa [convolutionMatrix,mul_assoc] using he.symm

private lemma central_comm {G : Type} [Group G] [Fintype G] (f h : G → ℝ)
    (hc : ∀ a b, IsConj a b → f a = f b) :
    convolutionMatrix f * convolutionMatrix h = convolutionMatrix h * convolutionMatrix f := by
  ext i j
  rw [matrix_convolution, matrix_convolution]
  let g := i⁻¹*j
  let e : G ≃ G :=
    { toFun := fun u => g*u⁻¹
      invFun := fun u => u⁻¹*g
      left_inv := fun u => by simp
      right_inv := fun u => by simp }
  change (∑ u, f u * h (u⁻¹*g)) = ∑ u, h u * f (u⁻¹*g)
  rw [← e.sum_comp (fun u => f u * h (u⁻¹*g))]
  apply sum_congr rfl
  intro u _
  change f (g*u⁻¹) * h ((g*u⁻¹)⁻¹*g) = _
  have hswap : IsConj (g*u⁻¹) (u⁻¹*g) :=
    isConj_iff.mpr ⟨g⁻¹,by simp⟩
  rw [hc _ _ hswap]
  simp [mul_comm]

/-- Reduce the exact registered finite-group assertion to the symmetric-matrix assertion. -/
theorem group_of_matrix {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hm : ∀ A B : Matrix G G ℝ,
      (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) →
      (∀ i, A i i = 0) → (∀ i, B i i = 0) → A*B = B*A →
      (∀ i j, i ≠ j → ((A*A) i j + (A i j)^2) - ((B*B) i j + (B i j)^2) = A i j) →
      (∀ i j, i ≠ j → 2 * ((A*B) i j + A i j * B i j) = B i j) →
      ∀ i j, B i j = 0)
    (X : G → ℂ) (hX : IsSolution X) : ∀ g, (X g).im = 0 := by
  obtain ⟨h0,hinv,hcl,hq⟩ := hX
  let A := convolutionMatrix (fun g => (X g).re)
  let B := convolutionMatrix (fun g => (X g).im)
  have sym (i j : G) : X (i⁻¹*j) = X (j⁻¹*i) := by simpa using hinv (i⁻¹*j)
  have ha (i j : G) : A i j = A j i := congrArg Complex.re (sym i j)
  have hb (i j : G) : B i j = B j i := congrArg Complex.im (sym i j)
  have ha0 (i : G) : A i i = 0 := by simp [A,convolutionMatrix,h0]
  have hb0 (i : G) : B i i = 0 := by simp [B,convolutionMatrix,h0]
  have hc : A*B = B*A := central_comm _ _ (fun a b e => congrArg Complex.re (hcl a b e))
  have hneq (i j : G) (hij : i ≠ j) : i⁻¹*j ≠ 1 := fun e => hij <| (inv_mul_eq_one.mp e)
  have hr (i j : G) (hij : i ≠ j) :
      ((A*A) i j + (A i j)^2) - ((B*B) i j + (B i j)^2) = A i j := by
    have he := congrArg Complex.re (hq (i⁻¹*j) (hneq i j hij))
    simp only [Complex.re_sum, Complex.mul_re, Complex.sub_re, pow_two, sum_sub_distrib] at he
    dsimp only [A,B]
    rw [matrix_convolution, matrix_convolution]
    dsimp only [convolutionMatrix]
    nlinarith only [he]
  have hi (i j : G) (hij : i ≠ j) :
      2 * ((A*B) i j + A i j * B i j) = B i j := by
    have he := congrArg Complex.im (hq (i⁻¹*j) (hneq i j hij))
    simp only [Complex.im_sum, Complex.mul_im, Complex.sub_im, pow_two, sum_add_distrib] at he
    have hm' := congrFun (congrFun hc i) j
    dsimp only [A,B] at hm' ⊢
    rw [matrix_convolution, matrix_convolution] at hm'
    rw [matrix_convolution]
    dsimp only [convolutionMatrix]
    nlinarith only [he, hm']
  have hfin := hm A B ha hb ha0 hb0 hc hr hi
  intro g
  simpa [B,convolutionMatrix] using hfin 1 g

end CentralReality


theorem OMA.solution : type_of% @OMA.S_mo_425639.main := by
  classical
  intro G _ _ X hX g
  exact CentralReality.group_of_matrix (G := G)
    (fun A B => CentralReality.matrixReal A B) X hX g
