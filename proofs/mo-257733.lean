import OMAStatements.S_mo_257733
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
A counterexample with p = 151 and n = 5. For a root a of X^10 - 142,
Frobenius acts by a ↦ 92a. The monomials a^i for 1 ≤ i < 10 thus
have trace zero. The coefficient certificates below show the five
trace products have zero constant coefficient, while the norm product is 1.
-/

noncomputable section
namespace Trace257733

local instance : Fact (Nat.Prime 151) := ⟨by decide⟩

abbrev K := GaloisField 151 10
abbrev F := ZMod 151

private noncomputable abbrev fr : K ≃ₐ[F] K :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F K

private theorem fr_apply (a : K) : fr a = a ^ 151 := by
  simp [fr, ZMod.card]

private theorem c151 : (151 : K) = 0 := CharP.cast_eq_zero K 151

private theorem root_frob (a : K) (ha : a^10 = 142) : fr a = 92*a := by
  rw [fr_apply]
  calc
    a ^ 151 = (a^10)^15*a := by rw [← pow_mul, ← pow_succ]
    _ = (142:K)^15*a := by rw [ha]
    _ = 92*a := by
      have h := congrArg (algebraMap F K) (show (142 : F)^15 = 92 by decide)
      simpa only [map_pow, map_ofNat] using congrArg (· * a) h

private theorem root_exists_of_power (m N : ℕ) (hN : N = 10*m+1)
    (hcard : Nat.card K = N) (hpos : 1 < N) (hpow : (142 : K)^m = 1) :
    ∃ a : K, a^10 = 142 := by
  have hD := sub_dvd_pow_sub_pow (Polynomial.X^10 : Polynomial K)
    (Polynomial.C (142 : K)) m
  have hC : (Polynomial.C (142 : K))^m = 1 := by
    simpa only [map_pow, map_one] using congrArg Polynomial.C hpow
  rw [hC] at hD
  have hM : (Polynomial.X^N - Polynomial.X : Polynomial K) =
      ((Polynomial.X^10)^m - 1) * Polynomial.X := by
    rw [sub_mul, one_mul, ← pow_mul, ← pow_succ, hN]
  have hdvd : (Polynomial.X^10 - Polynomial.C (142 : K)) ∣
      (Polynomial.X^N - Polynomial.X : Polynomial K) := by
    rw [hM]
    exact dvd_mul_of_dvd_left hD _
  have hsplit := Polynomial.splits_X_pow_nat_card_sub_X (K := K)
  rw [hcard] at hsplit
  have hnon : (Polynomial.X^N - Polynomial.X : Polynomial K) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K hpos
  have hs := hsplit.of_dvd hnon hdvd
  have hdeg : (Polynomial.X^10 - Polynomial.C (142 : K)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < (10 : ℕ))]
    norm_num
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero hdeg
  exact ⟨a, sub_eq_zero.mp (by simpa using ha)⟩

private theorem root_exists : ∃ a : K, a^10 = 142 := by
  have h150 : (142 : F)^150 = 1 := by
    simpa only [ZMod.card] using
      FiniteField.pow_card_sub_one_eq_one (142 : F) (by decide)
  have h' := congrArg (algebraMap F K) h150
  have h : (142 : K)^150 = 1 := by
    simpa only [map_pow, map_one, map_ofNat] using h'
  have hperiod (k : ℕ) : (142 : K)^(150*k) = 1 := by rw [pow_mul, h, one_pow]
  exact root_exists_of_power (150 * 4108451966891145676) (151^10)
    (by norm_num1) (GaloisField.card 151 10 (by decide))
    (by norm_num1) (hperiod 4108451966891145676)

private def P0 (a : K) : K :=
    49 + (108) * a ^ 1 + (72) * a ^ 2 + (30) * a ^ 3 + (93) * a ^ 4 + (117) * a ^ 5 + (72) * a ^ 6 +
    (109) * a ^ 7 + (93) * a ^ 8 + (89) * a ^ 9

private def P1 (a : K) : K :=
    49 + (121) * a ^ 1 + (123) * a ^ 2 + (34) * a ^ 3 + (63) * a ^ 4 + (34) * a ^ 5 + (20) * a ^ 6 +
    (34) * a ^ 7 + (106) * a ^ 8 + (42) * a ^ 9

private def P2 (a : K) : K :=
    49 + (109) * a ^ 1 + (78) * a ^ 2 + (109) * a ^ 3 + (106) * a ^ 4 + (117) * a ^ 5 + (123) * a ^ 6 +
    (30) * a ^ 7 + (51) * a ^ 8 + (30) * a ^ 9

private def P3 (a : K) : K :=
    49 + (62) * a ^ 1 + (20) * a ^ 2 + (43) * a ^ 3 + (140) * a ^ 4 + (34) * a ^ 5 + (9) * a ^ 6 +
    (62) * a ^ 7 + (63) * a ^ 8 + (43) * a ^ 9

private def P4 (a : K) : K :=
    49 + (117) * a ^ 1 + (9) * a ^ 2 + (89) * a ^ 3 + (51) * a ^ 4 + (117) * a ^ 5 + (78) * a ^ 6 +
    (108) * a ^ 7 + (140) * a ^ 8 + (117) * a ^ 9

private def P5 (a : K) : K :=
    49 + (43) * a ^ 1 + (72) * a ^ 2 + (121) * a ^ 3 + (93) * a ^ 4 + (34) * a ^ 5 + (72) * a ^ 6 +
    (42) * a ^ 7 + (93) * a ^ 8 + (62) * a ^ 9

private theorem f0 (a : K) (h : fr a = 92*a) : fr (P0 a) = P1 a := by
  simp only [P0, P1, map_add, map_mul, map_pow, map_ofNat, h]
  linear_combination ((65) * a ^ 1 + (4035) * a ^ 2 + (154706) * a ^ 3 + (44122215) * a ^ 4 + (5106790610) * a ^ 5 +
    (289122914548) * a ^ 6 + (40268397042898) * a ^ 7 + (3160884450449882) * a ^ 8 +
    (278293783658963866) * a ^ 9) * c151

private theorem f1 (a : K) (h : fr a = 92*a) : fr (P1 a) = P2 a := by
  simp only [P1, P2, map_add, map_mul, map_pow, map_ofNat, h]
  linear_combination ((73) * a ^ 1 + (6894) * a ^ 2 + (175333) * a ^ 3 + (29889242) * a ^ 4 + (1484024621) * a ^ 5 +
    (80311920707) * a ^ 6 + (12560784398702) * a ^ 7 + (3602728513415995) * a ^ 8 +
    (131329650715466094) * a ^ 9) * c151

private theorem f2 (a : K) (h : fr a = 92*a) : fr (P2 a) = P3 a := by
  simp only [P2, P3, map_add, map_mul, map_pow, map_ofNat, h]
  linear_combination ((66) * a ^ 1 + (4372) * a ^ 2 + (562099) * a ^ 3 + (50289836) * a ^ 4 + (5106790610) * a ^ 5 +
    (493918312353) * a ^ 6 + (11083045057678) * a ^ 7 + (1733388247020903) * a ^ 8 +
    (93806893368190067) * a ^ 9) * c151

private theorem f3 (a : K) (h : fr a = 92*a) : fr (P3 a) = P4 a := by
  simp only [P3, P4, map_add, map_mul, map_pow, map_ofNat, h]
  linear_combination ((37) * a ^ 1 + (1121) * a ^ 2 + (221745) * a ^ 3 + (66420539) * a ^ 4 + (1484024621) * a ^ 5 +
    (36140364318) * a ^ 6 + (22904959785868) * a ^ 7 + (2141244305143468) * a ^ 8 +
    (134456547161072429) * a ^ 9) * c151

private theorem f4 (a : K) (h : fr a = 92*a) : fr (P4 a) = P5 a := by
  simp only [P4, P5, map_add, map_mul, map_pow, map_ofNat, h]
  linear_combination ((71) * a ^ 1 + (504) * a ^ 2 + (458961) * a ^ 3 + (24196053) * a ^ 4 + (5106790610) * a ^ 5 +
    (313216490760) * a ^ 6 + (39898962207642) * a ^ 7 + (4758320678096597) * a ^ 8 +
    (365846884135941262) * a ^ 9) * c151

private theorem pp1 (a : K) (h : fr a = 92*a) : P0 a ^ (151^1) = P1 a := by
  rw [show (151:ℕ)^1 = 151^0 * 151 by rfl, pow_mul, pow_zero, pow_one, ← fr_apply]
  exact f0 a h

private theorem pp2 (a : K) (h : fr a = 92*a) : P0 a ^ (151^2) = P2 a := by
  rw [show (151:ℕ)^2 = 151^1 * 151 by rfl, pow_mul, pp1 a h, ← fr_apply]
  exact f1 a h

private theorem pp3 (a : K) (h : fr a = 92*a) : P0 a ^ (151^3) = P3 a := by
  rw [show (151:ℕ)^3 = 151^2 * 151 by rfl, pow_mul, pp2 a h, ← fr_apply]
  exact f2 a h

private theorem pp4 (a : K) (h : fr a = 92*a) : P0 a ^ (151^4) = P4 a := by
  rw [show (151:ℕ)^4 = 151^3 * 151 by rfl, pow_mul, pp3 a h, ← fr_apply]
  exact f3 a h

private theorem pp5 (a : K) (h : fr a = 92*a) : P0 a ^ (151^5) = P5 a := by
  rw [show (151:ℕ)^5 = 151^4 * 151 by rfl, pow_mul, pp4 a h, ← fr_apply]
  exact f4 a h

private theorem product0 (a : K) (ha : a^10 = 142) :
    P0 a * P0 a =
    (11) * a ^ 1 + (73) * a ^ 2 + (31) * a ^ 3 + (148) * a ^ 4 + (49) * a ^ 5 + (125) * a ^ 6 +
    (91) * a ^ 7 + (90) * a ^ 8 + (71) * a ^ 9 := by
  unfold P0
  linear_combination
    (66237 + (55518) * a ^ 1 + (53328) * a ^ 2 + (54012) * a ^ 3 + (46099) * a ^ 4 + (33090) * a ^ 5 +
    (28051) * a ^ 6 + (16554) * a ^ 7 + (7921) * a ^ 8) * ha +
    (62305 + (52279) * a ^ 1 + (50273) * a ^ 2 + (50915) * a ^ 3 + (43488) * a ^ 4 + (31355) * a ^ 5 +
    (26687) * a ^ 6 + (15889) * a ^ 7 + (7837) * a ^ 8 + (467) * a ^ 9) * c151

private theorem product1 (a : K) (ha : a^10 = 142) :
    P0 a * P1 a =
    (71) * a ^ 1 + (117) * a ^ 2 + (142) * a ^ 3 + (113) * a ^ 4 + (119) * a ^ 5 + (105) * a ^ 6 +
    (42) * a ^ 7 + (80) * a ^ 8 + (119) * a ^ 9 := by
  unfold P0 P1
  linear_combination
    (49476 + (35130) * a ^ 1 + (29127) * a ^ 2 + (29705) * a ^ 3 + (21138) * a ^ 4 + (19520) * a ^ 5 +
    (17462) * a ^ 6 + (13340) * a ^ 7 + (3738) * a ^ 8) * ha +
    (46543 + (33110) * a ^ 1 + (27540) * a ^ 2 + (28100) * a ^ 3 + (20035) * a ^ 4 + (18565) * a ^ 5 +
    (16681) * a ^ 6 + (12808) * a ^ 7 + (3831) * a ^ 8 + (387) * a ^ 9) * c151

private theorem product2 (a : K) (ha : a^10 = 142) :
    P0 a * P2 a =
    (114) * a ^ 1 + (56) * a ^ 2 + (40) * a ^ 3 + (148) * a ^ 4 + (78) * a ^ 5 + (139) * a ^ 6 +
    (97) * a ^ 7 + (84) * a ^ 8 + (66) * a ^ 9 := by
  unfold P0 P2
  linear_combination
    (69408 + (57928) * a ^ 1 + (50321) * a ^ 2 + (44639) * a ^ 3 + (32304) * a ^ 4 + (21456) * a ^ 5 +
    (10683) * a ^ 6 + (7329) * a ^ 7 + (2670) * a ^ 8) * ha +
    (65287 + (54545) * a ^ 1 + (47448) * a ^ 2 + (42131) * a ^ 3 + (30579) * a ^ 4 + (20463) * a ^ 5 +
    (10397) * a ^ 6 + (7281) * a ^ 7 + (2926) * a ^ 8 + (443) * a ^ 9) * c151

private theorem product3 (a : K) (ha : a^10 = 142) :
    P0 a * P3 a =
    (101) * a ^ 1 + (16) * a ^ 2 + (34) * a ^ 3 + (145) * a ^ 4 + (85) * a ^ 5 + (121) * a ^ 6 +
    (144) * a ^ 7 + (113) * a ^ 8 + (119) * a ^ 9 := by
  unfold P0 P3
  linear_combination
    (38000 + (35292) * a ^ 1 + (35604) * a ^ 2 + (32437) * a ^ 3 + (20188) * a ^ 4 + (16530) * a ^ 5 +
    (16064) * a ^ 6 + (9606) * a ^ 7 + (3827) * a ^ 8) * ha +
    (35751 + (33243) * a ^ 1 + (33556) * a ^ 2 + (30571) * a ^ 3 + (19112) * a ^ 4 + (15756) * a ^ 5 +
    (15292) * a ^ 6 + (9210) * a ^ 7 + (3878) * a ^ 8 + (321) * a ^ 9) * c151

private theorem product4 (a : K) (ha : a^10 = 142) :
    P0 a * P4 a =
    (77) * a ^ 1 + (143) * a ^ 2 + (110) * a ^ 3 + (88) * a ^ 4 + (99) * a ^ 5 + (78) * a ^ 6 +
    (78) * a ^ 7 + (116) * a ^ 8 + (82) * a ^ 9 := by
  unfold P0 P4
  linear_combination
    (71522 + (54855) * a ^ 1 + (60199) * a ^ 2 + (58959) * a ^ 3 + (53208) * a ^ 4 + (40670) * a ^ 5 +
    (35385) * a ^ 6 + (23341) * a ^ 7 + (10413) * a ^ 8) * ha +
    (67275 + (51658) * a ^ 1 + (56720) * a ^ 2 + (55545) * a ^ 3 + (50174) * a ^ 4 + (38474) * a ^ 5 +
    (33546) * a ^ 6 + (22259) * a ^ 7 + (10194) * a ^ 8 + (466) * a ^ 9) * c151

private theorem product5 (a : K) (ha : a^10 = 142) :
    P0 a * P5 a =
    1 := by
  unfold P0 P5
  linear_combination
    (55734 + (49830) * a ^ 1 + (43731) * a ^ 2 + (38958) * a ^ 3 + (28250) * a ^ 4 + (24915) * a ^ 5 +
    (19145) * a ^ 6 + (14043) * a ^ 7 + (5518) * a ^ 8) * ha +
    (52428 + (46909) * a ^ 1 + (41202) * a ^ 2 + (36757) * a ^ 3 + (26756) * a ^ 4 + (23644) * a ^ 5 +
    (18221) * a ^ 6 + (13492) * a ^ 7 + (5537) * a ^ 8 + (379) * a ^ 9) * c151

private theorem trace_mul_ofNat (c : ℕ) [c.AtLeastTwo] (a : K) :
    Algebra.trace F K ((OfNat.ofNat c : K) * a) =
      (OfNat.ofNat c : F) * Algebra.trace F K a := by
  simpa only [Algebra.smul_def, map_ofNat, smul_eq_mul] using
    (Algebra.trace F K).map_smul (OfNat.ofNat c : F) a

private theorem trace_monomial (a : K) (h : fr a = 92*a) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i < 10) : Algebra.trace F K (a^i) = 0 := by
  have q := Algebra.trace_eq_of_algEquiv fr (a^i)
  rw [map_pow, h, mul_pow] at q
  have hsm : Algebra.trace F K ((92 : K)^i * a^i) =
      (92 : F)^i * Algebra.trace F K (a^i) := by
    simpa only [Algebra.smul_def, map_pow, map_ofNat, smul_eq_mul] using
      (Algebra.trace F K).map_smul ((92 : F)^i) (a^i)
  rw [hsm] at q
  by_contra hn
  have hz : (92 : F)^i = 1 := mul_right_cancel₀ hn (by simpa using q)
  interval_cases i <;> revert hz <;> decide

theorem witness : ∃ x : K, x^(2*(1+151^5)) = 1 ∧
    ∀ j : ℕ, j < 5 → Algebra.trace F K (x^(1+151^j)) = 0 := by
  obtain ⟨a, ha⟩ := root_exists
  have h := root_frob a ha
  refine ⟨P0 a, ?_, ?_⟩
  · rw [Nat.mul_comm, pow_mul, pow_add, pow_one, pp5 a h, product5 a ha, one_pow]
  · intro j hj
    have ht (i : ℕ) (hi : 1 ≤ i) (hi' : i < 10) := trace_monomial a h i hi hi'
    interval_cases j
    · rw [pow_add, pow_one, show (151:ℕ)^0 = 1 by rfl, pow_one, product0 a ha]
      simp only [map_add, trace_mul_ofNat 11, trace_mul_ofNat 73, trace_mul_ofNat 31, trace_mul_ofNat 148, trace_mul_ofNat 49, trace_mul_ofNat 125, trace_mul_ofNat 91, trace_mul_ofNat 90, trace_mul_ofNat 71, ht 1 (by decide) (by decide), ht 2 (by decide) (by decide), ht 3 (by decide) (by decide), ht 4 (by decide) (by decide), ht 5 (by decide) (by decide), ht 6 (by decide) (by decide), ht 7 (by decide) (by decide), ht 8 (by decide) (by decide), ht 9 (by decide) (by decide), mul_zero, add_zero]
    · rw [pow_add, pow_one, pp1 a h, product1 a ha]
      simp only [map_add, trace_mul_ofNat 71, trace_mul_ofNat 117, trace_mul_ofNat 142, trace_mul_ofNat 113, trace_mul_ofNat 105, trace_mul_ofNat 42, trace_mul_ofNat 80, trace_mul_ofNat 119, ht 1 (by decide) (by decide), ht 2 (by decide) (by decide), ht 3 (by decide) (by decide), ht 4 (by decide) (by decide), ht 5 (by decide) (by decide), ht 6 (by decide) (by decide), ht 7 (by decide) (by decide), ht 8 (by decide) (by decide), ht 9 (by decide) (by decide), mul_zero, add_zero]
    · rw [pow_add, pow_one, pp2 a h, product2 a ha]
      simp only [map_add, trace_mul_ofNat 114, trace_mul_ofNat 56, trace_mul_ofNat 40, trace_mul_ofNat 148, trace_mul_ofNat 78, trace_mul_ofNat 139, trace_mul_ofNat 97, trace_mul_ofNat 84, trace_mul_ofNat 66, ht 1 (by decide) (by decide), ht 2 (by decide) (by decide), ht 3 (by decide) (by decide), ht 4 (by decide) (by decide), ht 5 (by decide) (by decide), ht 6 (by decide) (by decide), ht 7 (by decide) (by decide), ht 8 (by decide) (by decide), ht 9 (by decide) (by decide), mul_zero, add_zero]
    · rw [pow_add, pow_one, pp3 a h, product3 a ha]
      simp only [map_add, trace_mul_ofNat 101, trace_mul_ofNat 16, trace_mul_ofNat 34, trace_mul_ofNat 145, trace_mul_ofNat 85, trace_mul_ofNat 121, trace_mul_ofNat 144, trace_mul_ofNat 113, trace_mul_ofNat 119, ht 1 (by decide) (by decide), ht 2 (by decide) (by decide), ht 3 (by decide) (by decide), ht 4 (by decide) (by decide), ht 5 (by decide) (by decide), ht 6 (by decide) (by decide), ht 7 (by decide) (by decide), ht 8 (by decide) (by decide), ht 9 (by decide) (by decide), mul_zero, add_zero]
    · rw [pow_add, pow_one, pp4 a h, product4 a ha]
      simp only [map_add, trace_mul_ofNat 77, trace_mul_ofNat 143, trace_mul_ofNat 110, trace_mul_ofNat 88, trace_mul_ofNat 99, trace_mul_ofNat 78, trace_mul_ofNat 116, trace_mul_ofNat 82, ht 1 (by decide) (by decide), ht 2 (by decide) (by decide), ht 3 (by decide) (by decide), ht 4 (by decide) (by decide), ht 5 (by decide) (by decide), ht 6 (by decide) (by decide), ht 7 (by decide) (by decide), ht 8 (by decide) (by decide), ht 9 (by decide) (by decide), mul_zero, add_zero]

end Trace257733

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257733.main) := by
  intro h
  let _ : Fact (Nat.Prime 151) := ⟨by decide⟩
  exact (by decide : ¬ 151 ∣ 5) ((h 151 (by decide) 5 (by decide)).1 Trace257733.witness)
