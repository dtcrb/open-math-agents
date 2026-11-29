import OMAStatements.S_mo_483589
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# No logarithmic bound on faithful projective representation dimension over commutative rings

For distinct odd primes p<q take the central product of GL₂(F_p) and GL₂(F_q),
identifying their central involutions. A d-dimensional faithful projective action
over any commutative ring gives a d²-dimensional faithful adjoint action.
At each local ring, one of the two primes s is invertible in the residue field.
Conjugacy of a unipotent to all of its nonzero powers forces the appearance of
s−1 distinct eigenvalues whenever that unipotent acts nontrivially over the residue
field. A geometric-series argument lifts its triviality to the local ring and
explicit Weyl identities then kill the common central involution. Localization
at all maximal ideals recovers the global contradiction even for nonreduced rings.
The groups have order at most p⁴q⁴, whereas their representations require d²≥p−1.

Source: Carl Schildkraut, MathOverflow question 483589.
-/

namespace CrossChar

/-- Unipotent and Weyl-element identities needed for the common central element. -/
structure Witness {G : Type*} [Group G] (s : ℕ) (z : G) where
  x : G
  w : G
  torsion : x ^ s = 1
  pow_conj : ∀ a : ℕ, 0 < a → a < s → IsConj x (x ^ a)
  weyl : x * (w * x * w⁻¹) * x = w
  square : w ^ 2 = z

end CrossChar

namespace CrossChar

open Matrix

section Matrices

variable {K : Type*} [Field K]

private def scalarNeg (K : Type*) [Field K] : GL (Fin 2) K :=
  GeneralLinearGroup.scalar (Fin 2) (-1 : Kˣ)

private lemma scalarNeg_sq (K : Type*) [Field K] : scalarNeg K ^ 2 = 1 := by
  rw [scalarNeg, ← map_pow]
  have : (- (1 : Kˣ)) ^ 2 = 1 := by
    apply Units.ext
    simp [pow_two]
  rw [this, map_one]

private lemma scalarNeg_comm (g : GL (Fin 2) K) : scalarNeg K * g = g * scalarNeg K :=
  GeneralLinearGroup.scalar_commute _ _

private def uni (a : K) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] (by simp [Matrix.det_fin_two])

private def low (K : Type*) [Field K] : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; -1, 1] (by simp [Matrix.det_fin_two])

private def swapW (K : Type*) [Field K] : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])

private def scaleX (a : K) (ha : a ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1] (by simpa [Matrix.det_fin_two] using ha)

private lemma uni_zero : uni (0 : K) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [uni]

private lemma uni_mul (a b : K) : uni a * uni b = uni (a + b) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [uni, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma uni_pow (a : K) (n : ℕ) : uni a ^ n = uni ((n : K) * a) := by
  induction n with
  | zero => simp [uni_zero]
  | succ n IH => rw [pow_succ, IH, uni_mul, Nat.cast_succ, add_mul, one_mul]

private lemma uni_conj (a : K) (ha : a ≠ 0) :
    scaleX a ha * uni (1 : K) = uni a * scaleX a ha := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [uni, scaleX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swap_uni : swapW K * uni (1 : K) = low K * swapW K := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapW, uni, low, Matrix.mul_apply, Fin.sum_univ_two]

private lemma uni_low_uni : uni (1 : K) * low K * uni (1 : K) = swapW K := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapW, uni, low, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swap_sq : swapW K ^ 2 = scalarNeg K := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapW, scalarNeg, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two]

end Matrices

private abbrev PGL2 (p : ℕ) := GL (Fin 2) (ZMod p)

private lemma neg_ne_one (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    scalarNeg (ZMod p) ≠ 1 := by
  intro h
  have hh := GeneralLinearGroup.ext_iff _ _ |>.mp h (0 : Fin 2) (0 : Fin 2)
  have hm : (-1 : ZMod p) = 1 := by
    simpa [scalarNeg, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply] using hh
  have hz : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [hm]
      _ = 0 := add_neg_cancel 1
  have hnat : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hnat
  have hh' : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private def matrixWitness (p : ℕ) [Fact p.Prime] : Witness p (scalarNeg (ZMod p)) where
  x := uni (1 : ZMod p)
  w := swapW (ZMod p)
  torsion := by rw [uni_pow, ZMod.natCast_self, zero_mul, uni_zero]
  pow_conj a h0 hp := by
    have hnon : (a : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd h0 h)
    refine isConj_iff.mpr ⟨scaleX (a : ZMod p) hnon, ?_⟩
    rw [uni_pow, mul_one, uni_conj _ _, mul_assoc, mul_inv_cancel, mul_one]
  weyl := by rw [swap_uni, mul_assoc (low _) _ _, mul_inv_cancel, mul_one, uni_low_uni]
  square := swap_sq

private def witnessMap {G H : Type*} [Group G] [Group H] {s : ℕ} {z : G}
    (a : Witness s z) (f : G →* H) : Witness s (f z) where
  x := f a.x
  w := f a.w
  torsion := by simp [← map_pow, a.torsion]
  pow_conj d hd hs := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (a.pow_conj d hd hs)
    refine isConj_iff.mpr ⟨f g, ?_⟩
    simpa only [map_mul, map_pow, map_inv] using congrArg f hg
  weyl := by simpa only [map_mul, map_inv] using congrArg f a.weyl
  square := by simpa only [map_pow] using congrArg f a.square

section Quotient

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private def pairNeg : PGL2 p × PGL2 q := (scalarNeg (ZMod p), scalarNeg (ZMod q))

private lemma pairNeg_mul_self : pairNeg p q * pairNeg p q = 1 := by
  apply Prod.ext
  · exact (pow_two _).symm.trans (scalarNeg_sq (ZMod p))
  · exact (pow_two _).symm.trans (scalarNeg_sq (ZMod q))

private lemma pairNeg_inv : (pairNeg p q)⁻¹ = pairNeg p q :=
  (inv_eq_of_mul_eq_one_right (pairNeg_mul_self p q)).symm

private def centralPair : Subgroup (PGL2 p × PGL2 q) where
  carrier := {g | g = 1 ∨ g = pairNeg p q}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    change a = 1 ∨ a = pairNeg p q at ha
    change b = 1 ∨ b = pairNeg p q at hb
    change a * b = 1 ∨ a * b = pairNeg p q
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [pairNeg_mul_self]
  inv_mem' := by
    intro a ha
    change a = 1 ∨ a = pairNeg p q at ha
    change a⁻¹ = 1 ∨ a⁻¹ = pairNeg p q
    rcases ha with rfl | rfl <;> simp [pairNeg_inv]

private lemma pairNeg_comm (g : PGL2 p × PGL2 q) : pairNeg p q * g = g * pairNeg p q :=
  Prod.ext (scalarNeg_comm _) (scalarNeg_comm _)

private instance : (centralPair p q).Normal where
  conj_mem := by
    intro a ha b
    change a = 1 ∨ a = pairNeg p q at ha
    change b * a * b⁻¹ = 1 ∨ b * a * b⁻¹ = pairNeg p q
    rcases ha with rfl | rfl
    · simp
    · exact Or.inr (by rw [← pairNeg_comm, mul_assoc, mul_inv_cancel, mul_one])

private abbrev CentralQuot := (PGL2 p × PGL2 q) ⧸ centralPair p q

private def quotientLeft : PGL2 p →* CentralQuot p q :=
  (QuotientGroup.mk' (centralPair p q)).comp (MonoidHom.inl _ _)

private def quotientRight : PGL2 q →* CentralQuot p q :=
  (QuotientGroup.mk' (centralPair p q)).comp (MonoidHom.inr _ _)

private lemma quot_right_eq_left :
    quotientRight p q (scalarNeg (ZMod q)) = quotientLeft p q (scalarNeg (ZMod p)) := by
  let h := QuotientGroup.mk' (centralPair p q)
  have hz : h (pairNeg p q) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Or.inr rfl)
  have hm : (1, scalarNeg (ZMod q)) * pairNeg p q = (scalarNeg (ZMod p), 1) := by
    apply Prod.ext
    · exact one_mul _
    · exact (pow_two _).symm.trans (scalarNeg_sq (ZMod q))
  change h (1, scalarNeg (ZMod q)) = h (scalarNeg (ZMod p), 1)
  rw [← hm, map_mul, hz, mul_one]

private lemma quot_left_ne_one (hp : 2 < p) (hq : 2 < q) :
    quotientLeft p q (scalarNeg (ZMod p)) ≠ 1 := by
  intro h
  change ((scalarNeg (ZMod p), (1 : PGL2 q)) : CentralQuot p q) = 1 at h
  have ha := (QuotientGroup.eq_one_iff _).1 h
  change (scalarNeg (ZMod p), (1 : PGL2 q)) = 1 ∨
    (scalarNeg (ZMod p), (1 : PGL2 q)) = pairNeg p q at ha
  rcases ha with hl | hr
  · exact (neg_ne_one p hp) (congrArg Prod.fst hl)
  · exact (neg_ne_one q hq) (congrArg Prod.snd hr).symm

private lemma card_GL_upper (s : ℕ) [Fact s.Prime] : Nat.card (PGL2 s) ≤ s ^ 4 := by
  classical
  have : NeZero s := ⟨(Fact.out : s.Prime).ne_zero⟩
  calc
    Nat.card (PGL2 s) ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod s)) :=
      Nat.card_le_card_of_injective (fun x : PGL2 s => x.val) Units.val_injective
    _ = s ^ 4 := by
      change Nat.card (Fin 2 → Fin 2 → ZMod s) = s ^ 4
      rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]

private lemma card_quot_upper : Nat.card (CentralQuot p q) ≤ p ^ 4 * q ^ 4 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  calc
    Nat.card (CentralQuot p q) ≤ Nat.card (PGL2 p × PGL2 q) :=
      Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (centralPair p q))
    _ = Nat.card (PGL2 p) * Nat.card (PGL2 q) := Nat.card_prod _ _
    _ ≤ p ^ 4 * q ^ 4 := Nat.mul_le_mul (card_GL_upper p) (card_GL_upper q)

theorem family (hp : 2 < p) (hq : 2 < q) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (z : G), z ≠ 1 ∧ Nat.card G ≤ p ^ 4 * q ^ 4 ∧
      Nonempty (Witness p z) ∧ Nonempty (Witness q z) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let z := quotientLeft p q (scalarNeg (ZMod p))
  refine ⟨CentralQuot p q, inferInstance, inferInstance, z, quot_left_ne_one p q hp hq,
    card_quot_upper p q, ⟨witnessMap (matrixWitness p) (quotientLeft p q)⟩, ?_⟩
  rw [show z = quotientRight p q (scalarNeg (ZMod q)) from (quot_right_eq_left p q).symm]
  exact ⟨witnessMap (matrixWitness q) (quotientRight p q)⟩

end Quotient

end CrossChar

namespace CrossChar

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- The conjugation action of invertible matrices on the module of all matrices. -/
private def conjEnd (g : Matrix.GeneralLinearGroup I R) :
    Module.End R (Matrix I I R) :=
  LinearMap.mulLeftRight R (g.val, g.inv)

private theorem conjEnd_mul (g h : Matrix.GeneralLinearGroup I R) :
    conjEnd (g * h) = conjEnd g * conjEnd h := by
  apply LinearMap.ext
  intro M
  change (g.val * h.val) * M * (h.inv * g.inv) = g.val * (h.val * M * h.inv) * g.inv
  simp only [mul_assoc]

private theorem conjEnd_one :
    conjEnd (1 : Matrix.GeneralLinearGroup I R) = 1 := by
  apply LinearMap.ext
  intro M
  change 1 * M * 1 = M
  simp

private def conjUnits : Matrix.GeneralLinearGroup I R →* (Module.End R (Matrix I I R))ˣ :=
  (show Matrix.GeneralLinearGroup I R →* Module.End R (Matrix I I R) from
      { toFun := conjEnd, map_one' := conjEnd_one, map_mul' := conjEnd_mul }).toHomUnits

private theorem ker_conjUnits :
    (conjUnits (I := I) (R := R)).ker = Subgroup.center (Matrix.GeneralLinearGroup I R) := by
  ext g
  constructor
  · intro hg
    have he : conjEnd g = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    apply Subgroup.mem_center_iff.mpr
    intro h
    apply Units.ext
    have H := LinearMap.congr_fun he h.val
    change g.val * h.val * g.inv = h.val at H
    have hh := congrArg (· * g.val) H
    simpa [mul_assoc] using hh.symm
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply LinearMap.ext
    intro M
    change g.val * M * g.inv = M
    obtain ⟨r, hr⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
    have hc : g.val * M = M * g.val := by
      rw [← hr]
      exact Matrix.scalar_comm r (Commute.all _) M
    rw [hc, mul_assoc, g.val_inv, mul_one]

private noncomputable def adjLinear :
    Matrix.ProjGenLinGroup I R →* (Module.End R (Matrix I I R))ˣ :=
  QuotientGroup.lift _ conjUnits ker_conjUnits.symm.le

private theorem adjLinear_injective :
    Function.Injective (adjLinear (I := I) (R := R)) :=
  (QuotientGroup.injective_lift_iff _ _ _).2 ker_conjUnits.symm

/-- The faithful adjoint representation, in the standard basis of matrix units. -/
noncomputable def adjoint :
    Matrix.ProjGenLinGroup I R →* Matrix.GeneralLinearGroup (I × I) R :=
  (Units.mapEquiv (LinearMap.toMatrixAlgEquiv (Matrix.stdBasis R I I)).toMulEquiv).toMonoidHom.comp
    adjLinear

theorem adjoint_injective :
    Function.Injective (adjoint (I := I) (R := R)) :=
  (Units.mapEquiv (LinearMap.toMatrixAlgEquiv (Matrix.stdBasis R I I)).toMulEquiv).injective.comp
    adjLinear_injective

end CrossChar

namespace CrossChar

open Polynomial Module
open scoped Polynomial

private theorem exists_torsion_eigenvalue
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Nontrivial (Module.End K V)]
    {s : ℕ} (hs : s.Prime) (hch : (s : K) ≠ 0)
    (hsplit : ((Polynomial.X : K[X]) ^ s - Polynomial.C 1).Splits)
    (T : Module.End K V) (hT : T ≠ 1) (hpow : T ^ s = 1) :
    ∃ z : K, T.HasEigenvalue z ∧ IsPrimitiveRoot z s := by
  classical
  let f : K[X] := Polynomial.X ^ s - Polynomial.C 1
  have hf : Polynomial.aeval T f = 0 := by simp [f, hpow]
  have hm : (minpoly K T).Monic :=
    minpoly.monic ⟨f, Polynomial.monic_X_pow_sub_C 1 hs.ne_zero, hf⟩
  have hdiv : minpoly K T ∣ f := minpoly.dvd K T hf
  have hsep : f.Separable := separable_X_pow_sub_C 1 hch one_ne_zero
  have hsep' : (minpoly K T).Separable := hsep.of_dvd hdiv
  have hspl := hsplit.of_dvd (Polynomial.monic_X_pow_sub_C (1 : K) hs.ne_zero).ne_zero hdiv
  have ex : ∃ z ∈ (minpoly K T).roots, z ≠ 1 := by
    by_contra! h
    by_cases hu : (1 : K) ∈ (minpoly K T).roots
    · have he : (minpoly K T).roots = {1} := by
        apply (Multiset.Nodup.ext (Polynomial.nodup_roots hsep') (by simp)).2
        intro z
        simp only [Multiset.mem_singleton]
        exact ⟨h z, fun hz => by simpa only [hz] using hu⟩
      have heq : minpoly K T = X - C 1 := by
        simpa [he] using hspl.eq_prod_roots_of_monic hm
      have hh := minpoly.aeval K T
      rw [heq] at hh
      exact hT (by simpa [sub_eq_zero] using hh)
    · have hz : (minpoly K T).roots = 0 :=
        Multiset.eq_zero_iff_forall_notMem.mpr (fun z hz => hu (h z hz ▸ hz))
      have heq : minpoly K T = 1 := by
        simpa [hz] using hspl.eq_prod_roots_of_monic hm
      have hh := minpoly.aeval K T
      rw [heq] at hh
      exact (one_ne_zero : (1 : Module.End K V) ≠ 0) (by simpa using hh)
  obtain ⟨z,hz,hz1⟩ := ex
  have hz' := Polynomial.isRoot_of_mem_roots hz
  have hfz : f.IsRoot z :=
    Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hz').trans hdiv)
  have hzs : z ^ s = 1 := by simpa [f, Polynomial.IsRoot, sub_eq_zero] using hfz
  exact ⟨z, Module.End.hasEigenvalue_of_isRoot hz',
    isPrimitiveRoot_of_mem_nthRootsFinset hs ((Polynomial.mem_nthRootsFinset hs.pos 1).2 hzs) hz1⟩

private theorem dimension_of_power_conjugacy
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {s : ℕ} (hs : 0 < s) (T : (Module.End K V)ˣ) {ev : K}
    (hev : IsPrimitiveRoot ev s) (he : (T : Module.End K V).HasEigenvalue ev)
    (hb : ∀ a : ℕ, 0 < a → a < s → IsConj T (T ^ a)) :
    s - 1 ≤ Module.finrank K V := by
  classical
  have e (i : Fin (s-1)) : (T : Module.End K V).HasEigenvalue (ev ^ ((i : ℕ)+1)) := by
    let a := (i : ℕ)+1
    have ha : a < s := by dsimp [a]; omega
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have hpow : ((T ^ a : (Module.End K V)ˣ) : Module.End K V) v = (ev ^ a) • v := by
      simpa only [Units.val_pow_eq_pow_val] using hv.pow_apply a
    obtain ⟨g,hg⟩ := isConj_iff.mp (hb a (by dsimp [a]; omega) ha).symm
    have hmul : g * T ^ a = T * g := (mul_inv_eq_iff_eq_mul).1 hg
    let w := (g : Module.End K V) v
    have heq : (T : Module.End K V) w = (ev ^ a) • w := by
      have h := congrArg (fun Y : (Module.End K V)ˣ => (Y : Module.End K V) v) hmul
      change (g : Module.End K V) (((T ^ a : (Module.End K V)ˣ) : Module.End K V) v)
          = (T : Module.End K V) w at h
      rw [hpow, map_smul] at h
      exact h.symm
    have hne : w ≠ 0 := by
      intro hz
      apply hv.right
      have hm := congrArg (fun y : V => ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) y) hz
      rw [map_zero] at hm
      change (((g⁻¹ * g : (Module.End K V)ˣ) : Module.End K V) v) = 0 at hm
      simpa using hm
    exact Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr heq,hne⟩)
  choose v hv using fun i : Fin (s-1) =>
    (e i).exists_hasEigenvector
  have hinj : Function.Injective (fun i : Fin (s-1) => ev ^ ((i : ℕ)+1)) := by
    intro i j h
    have h' := hev.pow_inj (by omega : (i : ℕ)+1 < s) (by omega : (j : ℕ)+1 < s) h
    exact Fin.ext (by omega)
  have hli := (T : Module.End K V).eigenvectors_linearIndependent' _ hinj v hv
  simpa only [Fintype.card_fin] using LinearIndependent.fintype_card_le_finrank hli

theorem field_kill {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    {s : ℕ} (hs : s.Prime) (hch : (s : K) ≠ 0) (hd : Fintype.card I < s-1)
    (X : Matrix.GeneralLinearGroup I K) (hord : X^s=1)
    (hb : ∀ a : ℕ, 0 < a → a < s → IsConj X (X^a)) : X=1 := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · letI := hI
    apply Units.ext
    ext i j
    exact isEmptyElim i
  letI := hI
  let p : K[X] := Polynomial.X ^ s - Polynomial.C 1
  let L := Polynomial.SplittingField p
  have hsplit : ((Polynomial.X : L[X]) ^ s - Polynomial.C 1).Splits := by
    simpa [p] using Polynomial.SplittingField.splits p
  let f : Matrix.GeneralLinearGroup I K →* Matrix.GeneralLinearGroup I L :=
    Matrix.GeneralLinearGroup.map (algebraMap K L)
  let g : Matrix.GeneralLinearGroup I L →* (Module.End L (I → L))ˣ :=
    Units.map (Matrix.toLinAlgEquiv' : Matrix I I L ≃ₐ[L] Module.End L (I → L)).toMonoidHom
  let T := g (f X)
  have hch' : (s : L) ≠ 0 := by
    intro h
    apply hch
    apply (algebraMap K L).injective
    simpa only [map_natCast,map_zero] using h
  have hpow : (T : Module.End L (I → L)) ^ s = 1 := by
    have h := congrArg (fun Y => (g (f Y) : Module.End L (I → L))) hord
    simpa only [map_pow,map_one,Units.val_pow_eq_pow_val,Units.val_one] using h
  have hbc : ∀ a : ℕ, 0 < a → a < s → IsConj T (T^a) := by
    intro a ha has
    simpa only [MonoidHom.comp_apply, map_pow, T] using (g.comp f).map_isConj (hb a ha has)
  by_contra hne
  have hT : (T : Module.End L (I → L)) ≠ 1 := by
    intro h1
    apply hne
    apply Units.ext
    ext i j
    apply (algebraMap K L).injective
    have hh : (f X : Matrix I I L) = 1 := by
      apply (Matrix.toLinAlgEquiv' : Matrix I I L ≃ₐ[L] Module.End L (I → L)).injective
      rw [map_one]
      exact h1
    simpa [f, Matrix.one_apply] using congrArg (fun A : Matrix I I L => A i j) hh
  obtain ⟨z,hz,hpr⟩ := exists_torsion_eigenvalue hs hch' hsplit (T : Module.End L (I → L)) hT hpow
  have hle := dimension_of_power_conjugacy hs.pos T hpr hz hbc
  rw [Module.finrank_pi] at hle
  omega

end CrossChar

namespace CrossChar
open scoped BigOperators MatrixGroups
open Matrix IsLocalRing

theorem lift_pow_one {L I : Type*} [CommRing L] [IsLocalRing L] [Fintype I] [DecidableEq I]
    (X : GL I L) (s : ℕ) (hs : (s : ResidueField L) ≠ 0) (hpow : X ^ s = 1)
    (hred : Matrix.GeneralLinearGroup.map (n := I) (residue L) X = 1) : X = 1 := by
  classical
  let A : Matrix I I L := X
  let f := RingHom.mapMatrix (m := I) (residue L)
  have hf : f A = 1 := congrArg Units.val hred
  have ha : A ^ s = 1 := congrArg Units.val hpow
  let S : Matrix I I L := ∑ i ∈ Finset.range s, A ^ i
  have hfS : f S = (s : Matrix I I (ResidueField L)) := by
    simp [S, map_sum, map_pow, hf, nsmul_one]
  have hdet : IsUnit S.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have hU : IsUnit (s : Matrix I I (ResidueField L)) := by
      simpa using (isUnit_iff_ne_zero.mpr hs).map (algebraMap (ResidueField L) (Matrix I I (ResidueField L)))
    have hdd := (Matrix.isUnit_iff_isUnit_det _).mp (hfS.symm ▸ hU)
    simpa [f, RingHom.map_det] using hdd.ne_zero
  have huu := (Matrix.isUnit_iff_isUnit_det S).mpr hdet
  have hh : S * (A-1) = 0 := by
    simpa only [S, ha, sub_self] using geom_sum_mul A s
  apply Units.ext
  exact sub_eq_zero.mp ((huu.mul_right_inj).mp (hh.trans (mul_zero S).symm))

end CrossChar

namespace CrossChar
open scoped MatrixGroups
open Matrix IsLocalRing

universe v
theorem common_kill {R : Type v} [CommRing R] {G I : Type*}
    [Group G] [Fintype I] [DecidableEq I] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hd : Fintype.card I < p-1) {z : G}
    (u : Witness p z) (v : Witness q z) (σ : G →* GL I R)
    (kill : ∀ (K : Type v) [Field K] (s : ℕ), s.Prime → (s:K) ≠ 0 →
      Fintype.card I < s-1 → ∀ X : GL I K, X^s=1 →
      (∀ a : ℕ, 0<a → a<s → IsConj X (X^a)) → X=1) : σ z=1 := by
  classical
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro m hm
  let L := Localization.AtPrime m
  let τ : G →* GL I L := (GeneralLinearGroup.map (algebraMap R L)).comp σ
  let K := ResidueField L
  have aux (s : ℕ) (V : Witness s z) (hs : s.Prime) (hch : (s:K) ≠ 0)
      (hsd : Fintype.card I < s-1) : τ z=1 := by
    let e : G →* GL I K := (GeneralLinearGroup.map (residue L)).comp τ
    have hx : τ V.x = 1 := by
      apply lift_pow_one (τ V.x) s hch
      · rw [← map_pow,V.torsion,map_one]
      · change e V.x = 1
        apply kill K s hs hch hsd
        · rw [← map_pow,V.torsion,map_one]
        · intro a ha has
          simpa only [map_pow] using e.map_isConj (V.pow_conj a ha has)
    have hw : τ V.w=1 := by
      simpa only [map_mul,map_inv,hx,mul_one,one_mul,mul_inv_cancel] using
        (congrArg τ V.weyl).symm
    rw [← V.square,map_pow,hw,one_pow]
  have hn : (p:K) ≠ 0 ∨ (q:K) ≠ 0 :=
    ne_zero_or_ne_zero_of_nat_coprime ((Nat.coprime_primes hp hq).mpr hpq.ne)
  have hz : τ z=1 := hn.elim (fun h => aux p u hp h hd) (fun h => aux q v hq h (by omega))
  have hmat := congrArg (fun T : GL I L => T.val i j) hz
  rw [map_sub,sub_eq_zero]
  change (algebraMap R L) ((σ z).val i j) = (algebraMap R L) ((1:Matrix I I R) i j)
  simpa [τ, Matrix.one_apply] using hmat
end CrossChar

namespace CrossChar

set_option maxHeartbeats 850000 in
theorem sizes (C : ℝ) (hC : 0 < C) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      ∀ m d : ℕ, 0 < m → m ≤ p^4*q^4 → (d:ℝ) ≤ C * Real.log m → d*d < p-1 := by
  obtain ⟨b,hb⟩ := exists_nat_gt C
  let t := 100*(b+1)
  have ht : 100 ≤ t := by dsimp [t]; omega
  have ht' : 0 < t^4 := by positivity
  obtain ⟨p,hp,htp,hp'⟩ := Nat.exists_prime_lt_and_le_two_mul (t^4) ht'.ne'
  obtain ⟨q,hq,hpq,hq'⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have tp : 2 < p := ((show 2 < 100^4 by decide).trans_le (Nat.pow_le_pow_left ht 4)).trans htp
  refine ⟨p,q,hp,hq,tp,hpq,?_⟩
  intro m d hm hbound hd
  have pk : p ≤ 4*t^4 := by omega
  have qk : q ≤ 4*t^4 := by omega
  have mb : m ≤ (4*t^4)^8 := by
    calc
      m ≤ p^4*q^4 := hbound
      _ ≤ (4*t^4)^4*(4*t^4)^4 := Nat.mul_le_mul (Nat.pow_le_pow_left pk _) (Nat.pow_le_pow_left qk _)
      _ = (4*t^4)^8 := by ring
  have hlog : Real.log m ≤ 32 + 32*t := by
    have mR : (m : ℝ) ≤ (4 * (t:ℝ)^4)^8 := by exact_mod_cast mb
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hm : 0 < (m:ℝ)) mR
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    have h3 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0<t) : (0:ℝ)<t)
    norm_num1 at h1
    linarith only [h1,h2,h3]
  have bt : (100:ℝ) * ((b:ℝ)+1) = t := by dsimp [t]; push_cast; ring
  have ty : (100:ℝ) ≤ t := by exact_mod_cast ht
  have bound' : (d:ℝ) < (t:ℝ)^2 := by
    calc
      (d:ℝ) ≤ C * Real.log m := hd
      _ ≤ C * (32+32*t) := mul_le_mul_of_nonneg_left hlog hC.le
      _ < (b:ℝ) * (32+32*t) := mul_lt_mul_of_pos_right hb (by positivity)
      _ ≤ (t:ℝ)^2 := by
        rw [← bt]
        nlinarith only [sq_nonneg (b:ℝ), Nat.cast_nonneg (α := ℝ) b]
  have dd : d < t^2 := by exact_mod_cast bound'
  have dd' : d*d < t^4 := by
    calc
      d*d < (t^2)*(t^2) := Nat.mul_self_lt_mul_self dd
      _ = t^4 := by ring
  omega

end CrossChar

namespace CrossChar
open scoped MatrixGroups
universe u

theorem no_universal
    (kill : ∀ (K : Type u) [Field K] (I : Type) [Fintype I] [DecidableEq I] (s : ℕ),
      s.Prime → (s:K) ≠ 0 → Fintype.card I < s-1 → ∀ X : GL I K, X^s=1 →
      (∀ a : ℕ, 0<a → a<s → IsConj X (X^a)) → X=1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type u) [Group G] [Finite G], 2 ≤ Nat.card G →
        ∃ (R : Type u) (_ : CommRing R) (d : ℕ),
          0 < d ∧ (d:ℝ) ≤ C * Real.log (Nat.card G : ℝ) ∧
            ∃ ρ : G →* Matrix.ProjGenLinGroup (Fin d) R, Function.Injective ρ := by
  classical
  rintro ⟨C,hC,univ⟩
  obtain ⟨p,q,hp,hq,hp2,hpq,hsizes⟩ := sizes C hC
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨G,instG,finG,z,hz,hcard,⟨u⟩,⟨v⟩⟩ := family p q hp2 (hp2.trans hpq)
  letI : Nontrivial G := ⟨⟨z,1,hz⟩⟩
  have card2 : 2 ≤ Nat.card (ULift.{u} G) := by
    rw [Nat.card_ulift]
    exact Finite.one_lt_card
  obtain ⟨R,instR,d,hd,hlen,ρ,hρ⟩ := univ (ULift.{u} G) card2
  rw [Nat.card_ulift] at hlen
  have hdim : Fintype.card (Fin d × Fin d) < p-1 := by
    simpa using hsizes (Nat.card G) d Nat.card_pos hcard hlen
  let e : G ≃* ULift.{u} G := MulEquiv.ulift.symm
  let σ := (adjoint (I:=Fin d) (R:=R)).comp (ρ.comp e.toMonoidHom)
  have hσ : Function.Injective σ := adjoint_injective.comp (hρ.comp e.injective)
  have h := common_kill hp hq hpq hdim u v σ (fun K F => @kill K F (Fin d × Fin d) _ _)
  exact hz (hσ (h.trans (map_one σ).symm))
end CrossChar
 
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483589.main) := by
  apply CrossChar.no_universal
  intro K F I fi de s hs hch hd X hord hb
  exact CrossChar.field_kill hs hch hd X hord hb
