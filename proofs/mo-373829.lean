import OMAStatements.S_mo_373829
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.ULift
import Mathlib.Tactic.Order

-- A height-two counterexample to the rigid-endomorphism statement.
-- Twenty-eight thin vertices and sixteen finite antichains are described by the
-- forty-four tags below. The computation in the proof concerns only these tags,
-- not the expanded poset. The oversized antichains force the thin pins, after
-- which the bit flip on a single twisted matching square commutes with the map.

namespace RigidPoset373829

abbrev Thin := Fin 14 × Bool
abbrev Tag := Thin ⊕ Fin 16

def size (j : Fin 16) : ℕ := 100 * 4 ^ (15 - j.val)

abbrev V := Thin ⊕ (Σ j : Fin 16, Fin (size j))

def tag : V → Tag
  | .inl t => .inl t
  | .inr j => .inr j.1

def base (i : Fin 4) : Fin 14 := ⟨i.val, by omega⟩
def guard (k : Bool) : Fin 14 := if k then 5 else 4
def prelim : Fin 14 := 6
def marker (i : Fin 3) : Fin 14 := ⟨7 + i.val, by omega⟩
def gadget (i : Fin 2) (b : Bool) : Fin 14 :=
  ⟨10 + 2 * i.val + b.toNat, by cases b <;> simp <;> omega⟩

def center (j : Fin 16) : Thin :=
  (⟨if j.val / 2 < 4 then j.val / 2 else j.val / 2 + 2,
      by split <;> omega⟩, j.val % 2 == 1)

def side : Tag → Bool
  | .inl t => t.2
  | .inr j => !(center j).2

-- B₀,…,B₃,G₀,G₁,T,M₀,M₁,M₂,X₀₀,…,X₁₁, in this order.
def coreHalf (a b : Nat) : Bool :=
  if a < 4 then
    if b < 4 then a != b
    else if b == 4 then true
    else if b == 5 then a != 1
    else if b == 6 then a == 0
    else if b < 10 then a == b - 6
    else false
  else if a == 4 then decide (5 ≤ b) && decide (b ≤ 7)
  else if a == 5 then decide (6 ≤ b) && decide (b ≤ 9) && b != 7
  else if a == 6 then false
  else if a < 10 then decide (10 ≤ b) && (a == 7 || a == 8 + (b - 10) / 2)
  else decide (10 ≤ b) && (((a - 10) % 2 != (b - 10) % 2) ==
                  (((a - 10) / 2 == 1) && ((b - 10) / 2 == 1)))

def core (a b : Fin 14) : Bool := coreHalf (min a.val b.val) (max a.val b.val)

def leafAdj (j : Fin 16) (t : Thin) : Bool :=
  t.2 == (center j).2 &&
    (t.1 == (center j).1 ||
      (decide (8 ≤ j.val) && t.1 == guard (decide (12 ≤ j.val))))

def connected : Tag → Tag → Bool
  | .inl a, .inl b => core a.1 b.1
  | .inl t, .inr j | .inr j, .inl t => leafAdj j t
  | .inr _, .inr _ => false

def edge (a b : Tag) : Bool := (!side a) && side b && connected a b

def tagLE (a b : Tag) : Prop := a = b ∨ edge a b = true
instance (a b : Tag) : Decidable (tagLE a b) := inferInstanceAs (Decidable (_ ∨ _))

def leV (a b : V) : Prop := a = b ∨ edge (tag a) (tag b) = true

lemma no_edge_chain {a b c : Tag} (hab : edge a b = true) (hbc : edge b c = true) :
    False := by
  have hb : side b = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hab).1).2
  have hn : (!side b) = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hbc).1).1
  simp [hb] at hn

instance vPartialOrder : PartialOrder V where
  le := leV
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact (no_edge_chain hab hbc).elim
  le_antisymm a b hab hba := by
    rcases hab with hab | hab
    · exact hab
    rcases hba with hba | hba
    · exact hba.symm
    · exact (no_edge_chain hab hba).elim

instance vDecidableLE (a b : V) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = b ∨ edge (tag a) (tag b) = true))

lemma tagLE_of_le {a b : V} (h : a ≤ b) : tagLE (tag a) (tag b) :=
  h.elim (fun q => Or.inl (congrArg tag q)) Or.inr

lemma thin_of_tag_eq {x : V} {t : Thin} (h : tag x = .inl t) : x = .inl t := by
  cases x <;> simp_all [tag]

lemma leV_iff (a b : V) : a ≤ b ↔ a = b ∨ edge (tag a) (tag b) = true := Iff.rfl

lemma edge_of_le_of_ne {a b : V} (h : a ≤ b) (hn : a ≠ b) :
    edge (tag a) (tag b) = true := h.resolve_left hn

lemma le_of_thin_tagLE {a b : Thin} (h : tagLE (.inl a) (.inl b)) :
    ((.inl a : V) ≤ .inl b) :=
  h.elim (fun q => Or.inl (congrArg Sum.inl (Sum.inl.inj q))) Or.inr

def Admissible (E : Thin → Bool) (c : Thin) (t : Tag) : Prop :=
  (E c = true → t = .inl c) ∧
    ∀ p : Thin, E p = true →
      (tagLE (.inl c) (.inl p) → tagLE t (.inl p)) ∧
      (tagLE (.inl p) (.inl c) → tagLE (.inl p) t)

instance (E : Thin → Bool) (c : Thin) (t : Tag) : Decidable (Admissible E c t) :=
  inferInstanceAs (Decidable ((_ → _) ∧ ∀ _ : Thin, _ → (_ → _) ∧ (_ → _)))

lemma admissible_image (f : V →o V) (E : Thin → Bool)
    (hfix : ∀ c : Thin, E c = true → f (.inl c) = .inl c) (c : Thin) :
    Admissible E c (tag (f (.inl c))) := by
  constructor
  · intro hc
    rw [hfix c hc]
    rfl
  · intro p hp
    constructor
    · intro h
      have h' := f.monotone (le_of_thin_tagLE h)
      rw [hfix p hp] at h'
      exact tagLE_of_le h'
    · intro h
      have h' := f.monotone (le_of_thin_tagLE h)
      rw [hfix p hp] at h'
      exact tagLE_of_le h'

def toNeighbor (j : Fin 16) (t : Tag) (k : Fin 16) : Prop :=
  if side (.inr j) then edge t (.inr k) = true else edge (.inr k) t = true

instance (j : Fin 16) (t : Tag) (k : Fin 16) : Decidable (toNeighbor j t k) := by
  unfold toNeighbor
  split <;> infer_instance

def neighbor (j : Fin 16) (c : Thin) : Prop := toNeighbor j (.inl c) j
instance (j : Fin 16) (c : Thin) : Decidable (neighbor j c) :=
  inferInstanceAs (Decidable (toNeighbor j (.inl c) j))

lemma common_bound_from_images (f : V →o V) {j k : Fin 16} {x y : V}
    (hx : tag x = .inr j) (hy : tag y = .inr j)
    (hfx : tag (f x) = .inr k) (hfy : tag (f y) = .inr k) (hxy : f x ≠ f y)
    {c : Thin} (hc : neighbor j c) : toNeighbor j (tag (f (.inl c))) k := by
  unfold neighbor at hc
  unfold toNeighbor at hc ⊢
  by_cases hj : side (.inr j) = true
  · rw [if_pos hj] at hc ⊢
    have h₁ : (Sum.inl c : V) ≤ x := Or.inr (by
      change edge (.inl c) (tag x) = true
      rw [hx]
      exact hc)
    have h₂ : (Sum.inl c : V) ≤ y := Or.inr (by
      change edge (.inl c) (tag y) = true
      rw [hy]
      exact hc)
    by_cases h : f (.inl c) = f x
    · have hn : f (.inl c) ≠ f y := fun hh => hxy (h.symm.trans hh)
      simpa only [hfy] using edge_of_le_of_ne (f.monotone h₂) hn
    · simpa only [hfx] using edge_of_le_of_ne (f.monotone h₁) h
  · rw [if_neg hj] at hc ⊢
    have h₁ : x ≤ (Sum.inl c : V) := Or.inr (by
      change edge (tag x) (.inl c) = true
      rw [hx]
      exact hc)
    have h₂ : y ≤ (Sum.inl c : V) := Or.inr (by
      change edge (tag y) (.inl c) = true
      rw [hy]
      exact hc)
    by_cases h : f x = f (.inl c)
    · have hn : f y ≠ f (.inl c) := fun hh => hxy (h.trans hh.symm)
      simpa only [hfy] using edge_of_le_of_ne (f.monotone h₂) hn
    · simpa only [hfx] using edge_of_le_of_ne (f.monotone h₁) h

lemma known_neighbor_of_image (f : V →o V) {j k : Fin 16} {x : V}
    (hx : tag x = .inr j) (hf : tag (f x) = .inr k)
    {c : Thin} (hc : neighbor j c) (hfix : f (.inl c) = .inl c) :
    toNeighbor j (.inl c) k := by
  have hn : (Sum.inl c : V) ≠ f x := by
    intro h
    have h' : (Sum.inl c : Tag) = Sum.inr k := by
      calc
        _ = tag (Sum.inl c : V) := rfl
        _ = tag (f x) := congrArg tag h
        _ = Sum.inr k := hf
    cases h'
  unfold neighbor at hc
  unfold toNeighbor at hc ⊢
  by_cases hj : side (.inr j) = true
  · rw [if_pos hj] at hc ⊢
    have h : (Sum.inl c : V) ≤ x := Or.inr (by
      change edge (.inl c) (tag x) = true
      rw [hx]
      exact hc)
    have h' := f.monotone h
    rw [hfix] at h'
    have he := edge_of_le_of_ne h' hn
    change edge (.inl c) (tag (f x)) = true at he
    rwa [hf] at he
  · rw [if_neg hj] at hc ⊢
    have h : x ≤ (Sum.inl c : V) := Or.inr (by
      change edge (tag x) (.inl c) = true
      rw [hx]
      exact hc)
    have h' := f.monotone h
    rw [hfix] at h'
    have he := edge_of_le_of_ne h' (Ne.symm hn)
    change edge (tag (f x)) (.inl c) = true at he
    rwa [hf] at he

end RigidPoset373829

namespace RigidPoset373829

/-- In a large twin class, if at most one vertex of the class is hit from within, there are
two unhit vertices of the class with the same image. The residual finset U excludes already
pinned classes that cannot send anything to S or receive anything from S. -/
theorem unhit_collision {α : Type*} [DecidableEq α] (f : α → α) (U S : Finset α)
    (_hSU : S ⊆ U) (hlarge : 2 * (U \ S).card + 2 < S.card)
    (hout : ∀ a ∈ S, f a ∈ U) (hin : ∀ a, f a ∈ S → a ∈ U)
    (hone : (S.image f ∩ S).card ≤ 1) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (∀ x, f x ≠ a) ∧
      (∀ x, f x ≠ b) ∧ f a = f b := by
  classical
  let V := U \ S
  let H := S ∩ U.image f
  let B := S.image f ∩ S
  let W := S \ U.image f
  have hH : H ⊆ V.image f ∪ B := by
    intro a ha
    obtain ⟨haS, haU⟩ := Finset.mem_inter.mp ha
    obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp haU
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxS, rfl⟩, haS⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩, rfl⟩)
  have hHsize : H.card ≤ V.card + 1 := by
    calc
      H.card ≤ (V.image f ∪ B).card := Finset.card_le_card hH
      _ ≤ (V.image f).card + B.card := Finset.card_union_le _ _
      _ ≤ V.card + 1 := Nat.add_le_add Finset.card_image_le hone
  have hWout : W.image f ⊆ V ∪ B := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    by_cases hfa : f x ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxS, rfl⟩, hfa⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hout x hxS, hfa⟩)
  have hWsize : (W.image f).card ≤ V.card + 1 := by
    calc
      (W.image f).card ≤ (V ∪ B).card := Finset.card_le_card hWout
      _ ≤ V.card + B.card := Finset.card_union_le _ _
      _ ≤ V.card + 1 := Nat.add_le_add_left hone _
  have hpartition : W.card + H.card = S.card := Finset.card_sdiff_add_card_inter _ _
  have hcard : (W.image f).card < W.card := by
    change 2 * V.card + 2 < S.card at hlarge
    omega
  have hnoinj : ¬ Set.InjOn f (W : Set α) := Finset.not_injOn_of_card_image_lt hcard
  have hab : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ f a = f b := by
    by_contra h
    apply hnoinj
    intro a ha b hb heq
    by_contra hne
    exact h ⟨a, ha, b, hb, hne, heq⟩
  obtain ⟨a, ha, b, hb, hab, heq⟩ := hab
  have untouched (z : α) (hz : z ∈ W) : ∀ x, f x ≠ z := by
    intro x hx
    obtain ⟨hzS, hznot⟩ := Finset.mem_sdiff.mp hz
    apply hznot
    exact Finset.mem_image.mpr ⟨x, hin x (hx.symm ▸ hzS), hx⟩
  exact ⟨a, (Finset.mem_sdiff.mp ha).1, b, (Finset.mem_sdiff.mp hb).1,
    hab, untouched a ha, untouched b hb, heq⟩

/-- The transposition of two unhit points in one fiber commutes with the function. -/
theorem swap_commutes_of_unhit {α : Type*} [DecidableEq α] (f : α → α)
    {a b : α} (ha : ∀ x, f x ≠ a) (hb : ∀ x, f x ≠ b) (heq : f a = f b) :
    ∀ x, Equiv.swap a b (f x) = f (Equiv.swap a b x) := by
  intro x
  rw [Equiv.swap_apply_of_ne_of_ne (ha x) (hb x)]
  rcases eq_or_ne x a with rfl | hxa
  · simpa using heq
  rcases eq_or_ne x b with rfl | hxb
  · simpa using heq.symm
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Swapping incomparable twins is an order automorphism. -/
def twin_swap {α : Type*} [PartialOrder α] [DecidableEq α] {a b : α}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (ht : ∀ z, z ≠ a → z ≠ b → (a ≤ z ↔ b ≤ z) ∧ (z ≤ a ↔ z ≤ b)) : α ≃o α where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro x y
    change Equiv.swap a b x ≤ Equiv.swap a b y ↔ x ≤ y
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · subst y
        simp
      by_cases hyb : y = b
      · subst y
        simp [hab, hba]
      simpa [Equiv.swap_apply_of_ne_of_ne hya hyb] using (ht y hya hyb).1.symm
    by_cases hxb : x = b
    · subst x
      by_cases hya : y = a
      · subst y
        simp [hab, hba]
      by_cases hyb : y = b
      · subst y
        simp
      simpa [Equiv.swap_apply_of_ne_of_ne hya hyb] using (ht y hya hyb).1
    by_cases hya : y = a
    · subst y
      simpa [Equiv.swap_apply_of_ne_of_ne hxa hxb] using (ht x hxa hxb).2.symm
    by_cases hyb : y = b
    · subst y
      simpa [Equiv.swap_apply_of_ne_of_ne hxa hxb] using (ht x hxa hxb).2
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]


/-- The counting step with a larger finite target set O, but one fixed output per large
already-handled class. Incoming hits on S may only come from S or R. -/
theorem unhit_collision_extra {α : Type*} [DecidableEq α] (f : α → α)
    (S R O : Finset α) (hlarge : 2 * R.card + O.card + 2 < S.card)
    (hout : ∀ a ∈ S, f a ∉ S → f a ∈ R ∪ O)
    (hin : ∀ a, a ∉ S → f a ∈ S → a ∈ R)
    (hone : (S.image f ∩ S).card ≤ 1) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (∀ x, f x ≠ a) ∧
      (∀ x, f x ≠ b) ∧ f a = f b := by
  classical
  let I := S.image f ∪ R.image f
  let H := S ∩ I
  let B := S.image f ∩ S
  let W := S \ I
  have hH : H ⊆ R.image f ∪ B := by
    intro a ha
    obtain ⟨haS, haI⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_union.mp haI with h | h
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, haS⟩)
    · exact Finset.mem_union_left _ h
  have hHsize : H.card ≤ R.card + 1 := by
    calc
      H.card ≤ (R.image f ∪ B).card := Finset.card_le_card hH
      _ ≤ (R.image f).card + B.card := Finset.card_union_le _ _
      _ ≤ R.card + 1 := Nat.add_le_add Finset.card_image_le hone
  have hWout : W.image f ⊆ (R ∪ O) ∪ B := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    by_cases hfa : f x ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxS, rfl⟩, hfa⟩)
    · exact Finset.mem_union_left _ (hout x hxS hfa)
  have hWsize : (W.image f).card ≤ R.card + O.card + 1 := by
    calc
      (W.image f).card ≤ ((R ∪ O) ∪ B).card := Finset.card_le_card hWout
      _ ≤ (R ∪ O).card + B.card := Finset.card_union_le _ _
      _ ≤ R.card + O.card + 1 := Nat.add_le_add (Finset.card_union_le _ _) hone
  have hpartition : W.card + H.card = S.card := Finset.card_sdiff_add_card_inter _ _
  have hcard : (W.image f).card < W.card := by omega
  have hnoinj : ¬ Set.InjOn f (W : Set α) := Finset.not_injOn_of_card_image_lt hcard
  have hab : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ f a = f b := by
    by_contra h
    apply hnoinj
    intro a ha b hb heq
    by_contra hne
    exact h ⟨a, ha, b, hb, hne, heq⟩
  obtain ⟨a, ha, b, hb, hab, heq⟩ := hab
  have untouched (z : α) (hz : z ∈ W) : ∀ x, f x ≠ z := by
    intro x hx
    obtain ⟨hzS, hznot⟩ := Finset.mem_sdiff.mp hz
    apply hznot
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxS, hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x, hin x hxS (hx.symm ▸ hzS), hx⟩)
  exact ⟨a, (Finset.mem_sdiff.mp ha).1, b, (Finset.mem_sdiff.mp hb).1,
    hab, untouched a ha, untouched b hb, heq⟩

/-- A rigid endomorphism has two distinct internal images in each sufficiently large
twin class, given restricted incoming hits and at most one external image per handled class. -/
theorem rigid_two_internal {V J : Type*} [DecidableEq V] [PartialOrder V] [DecidableEq J]
    (f : V →o V)
    (hr : ∀ e : V ≃o V, Function.Commute (f : V → V) (e : V → V) →
      e = OrderIso.refl V)
    (A R : Finset V) (H : Finset J) (cls : V → J)
    (hswap : ∀ x ∈ A, ∀ y ∈ A, ∃ e : V ≃o V, ∀ v, e v = Equiv.swap x y v)
    (hin : ∀ x, x ∉ A → f x ∈ A → x ∈ R)
    (hout : ∀ x ∈ A, f x ∉ A → f x ∉ R → cls (f x) ∈ H)
    (huniq : ∀ x ∈ A, ∀ y ∈ A, f x ∉ A → f x ∉ R → f y ∉ A → f y ∉ R →
      cls (f x) = cls (f y) → f x = f y)
    (hsize : 2 * R.card + H.card + 2 < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, f x ∈ A ∧ f y ∈ A ∧ f x ≠ f y := by
  classical
  by_contra h
  let O := A.image f \ (A ∪ R)
  have hO (a : V) (ha : a ∈ O) : ∃ x ∈ A, f x = a ∧ a ∉ A ∧ a ∉ R := by
    obtain ⟨haI, haN⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp haI
    exact ⟨x, hx, hxa, fun hA => haN (Finset.mem_union_left _ hA),
      fun hR => haN (Finset.mem_union_right _ hR)⟩
  have hclass : O.image cls ⊆ H := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨x, hx, rfl, hxA, hxR⟩ := hO a ha
    exact hout x hx hxA hxR
  have hci : Set.InjOn cls (O : Set V) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl, hxA, hxR⟩ := hO a ha
    obtain ⟨y, hy, rfl, hyA, hyR⟩ := hO b hb
    exact huniq x hx y hy hxA hxR hyA hyR hab
  have hcO : O.card ≤ H.card := by
    rw [← Finset.card_image_of_injOn hci]
    exact Finset.card_le_card hclass
  have hOout : ∀ a ∈ A, f a ∉ A → f a ∈ R ∪ O := by
    intro a ha haf
    by_cases hR : f a ∈ R
    · exact Finset.mem_union_left _ hR
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, fun hh => (Finset.mem_union.mp hh).elim haf hR⟩)
  have hOne : (A.image f ∩ A).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haI, haA⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbI, hbA⟩ := Finset.mem_inter.mp hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp haI
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hbI
    by_contra hne
    exact h ⟨x, hx, y, hy, haA, hbA, hne⟩
  obtain ⟨x, hx, y, hy, hxy, hxf, hyf, hfy⟩ :=
    unhit_collision_extra f A R O (by omega) hOout hin hOne
  obtain ⟨e, hev⟩ := hswap x hx y hy
  have hecomm : Function.Commute (f : V → V) (e : V → V) := by
    intro v
    rw [hev v, hev (f v)]
    exact (swap_commutes_of_unhit f hxf hyf hfy v).symm
  have hrefl := hr e hecomm
  have hpoint := congrArg (fun g : V ≃o V => g x) hrefl
  apply hxy.symm
  simpa [hev x] using hpoint

end RigidPoset373829

namespace RigidPoset373829

/-- The sign of the matching on the square of the four pairs. -/
def twisted_sign (i j : Fin 2) : Bool := decide (i = 1 ∧ j = 1)

private theorem eq_from_xor_false (x y : Bool) (h : Bool.xor x y = false) : x = y := by
  cases x <;> cases y <;> simp_all
private theorem second_from_xor_true (x y : Bool) (h : Bool.xor x y = true) : y = !x := by
  cases x <;> cases y <;> simp_all

/-- If four bit maps along the sides of a square respect its three untwisted matchings and
one twisted matching, they all commute with inversion. -/
theorem twisted_matchings (a b : Fin 2 → Bool → Bool)
    (preserves : ∀ (i j : Fin 2) (x y : Bool),
      Bool.xor x y = twisted_sign i j →
      Bool.xor (a i x) (b j y) = twisted_sign i j) :
    ∀ (i : Fin 2) (x : Bool),
      a i (!x) = !(a i x) ∧ b i (!x) = !(b i x) := by
  have e00 (x : Bool) : a 0 x = b 0 x :=
    eq_from_xor_false _ _ (by
      have h := preserves 0 0 x x (by simp [twisted_sign])
      simpa [twisted_sign] using h)
  have e01 (x : Bool) : a 0 x = b 1 x :=
    eq_from_xor_false _ _ (by
      have h := preserves 0 1 x x (by simp [twisted_sign])
      simpa [twisted_sign] using h)
  have e10 (x : Bool) : a 1 x = b 0 x :=
    eq_from_xor_false _ _ (by
      have h := preserves 1 0 x x (by simp [twisted_sign])
      simpa [twisted_sign] using h)
  have ea1 (x : Bool) : a 1 x = a 0 x := (e10 x).trans (e00 x).symm
  have eb0 (x : Bool) : b 0 x = a 0 x := (e00 x).symm
  have eb1 (x : Bool) : b 1 x = a 0 x := (e01 x).symm
  have mainflip (x : Bool) : a 0 (!x) = !(a 0 x) := by
    have h := preserves 1 1 x (!x) (by simp [twisted_sign])
    have h' : Bool.xor (a 1 x) (b 1 (!x)) = true := by simpa [twisted_sign] using h
    simpa only [ea1, eb1] using second_from_xor_true _ _ h'
  intro i x
  have hi : i = 0 ∨ i = 1 := by
    have hv : i.val = 0 ∨ i.val = 1 := by omega
    exact hv.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases hi with hi | hi
  · subst i
    exact ⟨mainflip x, by simpa only [eb0] using mainflip x⟩
  · subst i
    constructor
    · simpa only [ea1] using mainflip x
    · simpa only [eb1] using mainflip x

end RigidPoset373829

namespace RigidPoset373829
open scoped BigOperators

def pinRank (c : Thin) : Nat :=
  let k := c.1.val
  let b := c.2.toNat
  if k < 4 then 2*k+b
  else if k == 4 then 8+b
  else if k == 6 then 10+b
  else if k == 5 then 12+b
  else if k < 10 then 14+2*(k-7)+b
  else 20

def before (n : Nat) (c : Thin) : Bool := decide (pinRank c < n)

def prior (j : Fin 16) : Thin → Bool := before (pinRank (center j))

def earlier (j : Fin 16) : Finset (Fin 16) := Finset.univ.filter fun k => k < j

def later (j : Fin 16) : Finset (Fin 16) := Finset.univ.filter fun k => j < k


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma earlier_neighbors_known :
    ∀ (j k : Fin 16), k < j → ∀ c : Thin, neighbor k c → prior j c = true := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma exclude_incoming :
    ∀ (j k : Fin 16), k < j → ∃ c : Thin, neighbor k c ∧ ¬ toNeighbor k (.inl c) j := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma exclude_heavy_outgoing :
    ∀ (j k : Fin 16), k < j → ∃ c : Thin, neighbor j c ∧
      ∀ t : Tag, toNeighbor j t k → ¬ Admissible (prior j) c t := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma center_self_neighbor : ∀ j : Fin 16, neighbor j (center j) := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma center_forced :
    ∀ (j : Fin 16) (t : Tag), toNeighbor j t j →
      Admissible (prior j) (center j) t → t = .inl (center j) := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma thin_forced_or_center :
    ∀ c : Thin, pinRank c < 20 →
      (∃ j : Fin 16, center j = c) ∨
      ∀ t : Tag, Admissible (before (pinRank c)) c t → t = .inl c := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma weight_ineq :
    ∀ j : Fin 16, 2 * (28 + ∑ k ∈ later j, size k) + (earlier j).card + 2 < size j := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma all_nongadget_rank :
    ∀ c : Thin, c.1.val < 10 → pinRank c < 20 := by
  decide

end RigidPoset373829

namespace RigidPoset373829
open scoped BigOperators

def fatEmb (j : Fin 16) : Fin (size j) ↪ V :=
  ⟨fun a => .inr ⟨j, a⟩, by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩

def fatSet (j : Fin 16) : Finset V := Finset.univ.map (fatEmb j)

def thinSet : Finset V := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def residual (j : Fin 16) : Finset V :=
  thinSet ∪ (later j).biUnion fatSet

lemma mem_fatSet {j : Fin 16} {v : V} : v ∈ fatSet j ↔ tag v = .inr j := by
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
    rfl
  · cases v with
    | inl x =>
        intro h
        cases h
    | inr x =>
        rcases x with ⟨k, a⟩
        intro h
        have h' : k = j := Sum.inr.inj h
        subst k
        exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩

lemma thin_mem_residual (j : Fin 16) (a : Thin) : (.inl a : V) ∈ residual j :=
  Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

lemma later_mem_residual {j k : Fin 16} {x : V} (hjk : j < k)
    (hx : tag x = .inr k) : x ∈ residual j :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, mem_fatSet.mpr hx⟩)

lemma fatSet_card (j : Fin 16) : (fatSet j).card = size j := by
  simp [fatSet]

lemma residual_card_le (j : Fin 16) :
    (residual j).card ≤ 28 + ∑ k ∈ later j, size k := by
  calc
    _ ≤ thinSet.card + ((later j).biUnion fatSet).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      (by simp [thinSet, Fintype.card_prod])
      (by simpa only [fatSet_card] using
        (Finset.card_biUnion_le (s := later j) (t := fatSet)))

lemma old_class_of_not_residual (j : Fin 16) (x : V)
    (hA : x ∉ fatSet j) (hR : x ∉ residual j) :
    ∃ k : Fin 16, k < j ∧ tag x = .inr k := by
  cases x with
  | inl c => exact (hR (thin_mem_residual j c)).elim
  | inr a =>
      rcases a with ⟨k, t⟩
      rcases lt_trichotomy k j with hl | he | hg
      · exact ⟨k, hl, rfl⟩
      · subst k
        exact (hA (mem_fatSet.mpr rfl)).elim
      · exact (hR (later_mem_residual hg rfl)).elim

def classOf : V → Fin 16
  | .inl _ => 0
  | .inr a => a.1

lemma classOf_eq_of_tag {x : V} {k : Fin 16} (h : tag x = .inr k) :
    classOf x = k := by
  cases x with
  | inl c => cases h
  | inr a => exact Sum.inr.inj h

lemma fat_swaps (j : Fin 16) (x : V) (hx : x ∈ fatSet j) (y : V)
    (hy : y ∈ fatSet j) :
    ∃ e : V ≃o V, ∀ v, e v = Equiv.swap x y v := by
  by_cases he : x = y
  · subst y
    exact ⟨OrderIso.refl V, fun _ => by simp [Equiv.swap_self]⟩
  have tx := mem_fatSet.mp hx
  have ty := mem_fatSet.mp hy
  have hn (a b : V) (ha : tag a = .inr j) (hb : tag b = .inr j)
      (hab : a ≠ b) : ¬ a ≤ b := by
    intro h
    have h' := edge_of_le_of_ne h hab
    rw [ha, hb] at h'
    simp [edge, connected] at h'
  refine ⟨twin_swap (hn x y tx ty he) (hn y x ty tx (Ne.symm he)) ?_, fun _ => rfl⟩
  intro z hzx hzy
  simp [leV_iff, Ne.symm hzx, Ne.symm hzy, hzx, hzy, tx, ty]

lemma center_fixed (f : V →o V)
    (hr : ∀ e : V ≃o V, Function.Commute (f : V → V) (e : V → V) →
      e = OrderIso.refl V) (j : Fin 16)
    (hfix : ∀ c : Thin, prior j c = true → f (.inl c) = .inl c) :
    f (.inl (center j)) = .inl (center j) := by
  have hin (x : V) (hx : x ∉ fatSet j) (hfx : f x ∈ fatSet j) :
      x ∈ residual j := by
    by_contra hR
    obtain ⟨k, hk, tx⟩ := old_class_of_not_residual j x hx hR
    obtain ⟨c, hc, hno⟩ := exclude_incoming j k hk
    have hfixed := hfix c (earlier_neighbors_known j k hk c hc)
    exact hno (known_neighbor_of_image f tx (mem_fatSet.mp hfx) hc hfixed)
  have hout (x : V) (_hx : x ∈ fatSet j) (hfx : f x ∉ fatSet j)
      (hR : f x ∉ residual j) : classOf (f x) ∈ earlier j := by
    obtain ⟨k, hk, tx⟩ := old_class_of_not_residual j (f x) hfx hR
    rw [classOf_eq_of_tag tx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have huniq (x : V) (hx : x ∈ fatSet j) (y : V) (hy : y ∈ fatSet j)
      (hfx : f x ∉ fatSet j) (hRx : f x ∉ residual j)
      (hfy : f y ∉ fatSet j) (hRy : f y ∉ residual j)
      (he : classOf (f x) = classOf (f y)) : f x = f y := by
    by_contra hne
    obtain ⟨k, hk, tx⟩ := old_class_of_not_residual j (f x) hfx hRx
    obtain ⟨l, _, ty⟩ := old_class_of_not_residual j (f y) hfy hRy
    rw [classOf_eq_of_tag tx, classOf_eq_of_tag ty] at he
    subst l
    obtain ⟨c, hc, hno⟩ := exclude_heavy_outgoing j k hk
    exact hno _ (common_bound_from_images f (mem_fatSet.mp hx) (mem_fatSet.mp hy) tx ty hne hc)
      (admissible_image f (prior j) hfix c)
  have hsize : 2 * (residual j).card + (earlier j).card + 2 < (fatSet j).card := by
    rw [fatSet_card]
    have h₁ := residual_card_le j
    have h₂ := weight_ineq j
    omega
  obtain ⟨x, hx, y, hy, hfx, hfy, hne⟩ :=
    rigid_two_internal f hr (fatSet j) (residual j) (earlier j) classOf
      (fat_swaps j) hin hout huniq hsize
  have hb := common_bound_from_images f (mem_fatSet.mp hx) (mem_fatSet.mp hy)
    (mem_fatSet.mp hfx) (mem_fatSet.mp hfy) hne (center_self_neighbor j)
  exact thin_of_tag_eq (center_forced j _ hb (admissible_image f (prior j) hfix _))

lemma all_pins_fixed (f : V →o V)
    (hr : ∀ e : V ≃o V, Function.Commute (f : V → V) (e : V → V) →
      e = OrderIso.refl V) :
    ∀ c : Thin, pinRank c < 20 → f (.inl c) = .inl c := by
  have aux (n : ℕ) : ∀ c : Thin, pinRank c = n → n < 20 → f (.inl c) = .inl c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hcn hn
      have hfix (p : Thin) (hp : before (pinRank c) p = true) :
          f (.inl p) = .inl p := by
        have hpn : pinRank p < pinRank c := of_decide_eq_true hp
        rw [hcn] at hpn
        exact ih (pinRank p) hpn p rfl (hpn.trans hn)
      rcases thin_forced_or_center c (by simpa only [hcn] using hn) with ⟨j, rfl⟩ | ht
      · exact center_fixed f hr j hfix
      · exact thin_of_tag_eq (ht _ (admissible_image f _ hfix c))
  intro c hc
  exact aux (pinRank c) c rfl hc

end RigidPoset373829

namespace RigidPoset373829

def gThin (i : Fin 2) (b s : Bool) : Thin := (gadget i b, s)
def gPoint (i : Fin 2) (b s : Bool) : V := .inl (gThin i b s)

def flipThin (t : Thin) : Thin :=
  let k : Fin 14 :=
    match t.1.val with
    | 10 => 11 | 11 => 10 | 12 => 13 | 13 => 12 | _ => t.1
  (k, t.2)

def flipTag : Tag → Tag
  | .inl t => .inl (flipThin t)
  | .inr j => .inr j

def flipV : V → V
  | .inl t => .inl (flipThin t)
  | .inr x => .inr x


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma flipThin_twice : ∀ t, flipThin (flipThin t) = t := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma edge_flip_both : ∀ a b, edge (flipTag a) (flipTag b) = edge a b := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma flip_gThin : ∀ (i : Fin 2) (b s : Bool), flipThin (gThin i b s) = gThin i (!b) s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma flip_nongadget : ∀ t : Thin, t.1.val < 10 → flipThin t = t := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma classify_thin : ∀ t : Thin, t.1.val < 10 ∨ ∃ (i : Fin 2) (b : Bool), t = gThin i b t.2 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma gadget_pair_certificate :
    ∀ (i : Fin 2) (b s : Bool) (t : Tag),
      Admissible (before 20) (gThin i b s) t →
        ∃ c : Bool, t = .inl (gThin i c s) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma no_gadget_leaf_certificate :
    ∀ (j : Fin 16) (i : Fin 2) (b s : Bool), ∃ c : Thin, neighbor j c ∧ pinRank c < 20 ∧
      (if side (.inr j) then ¬ tagLE (.inl c) (.inl (gThin i b s))
       else ¬ tagLE (.inl (gThin i b s)) (.inl c)) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma matching_edge :
    ∀ (i j : Fin 2) (x y : Bool),
      edge (.inl (gThin i x false)) (.inl (gThin j y true)) = true ↔
        Bool.xor x y = twisted_sign i j := by decide

lemma flipV_involutive : Function.Involutive flipV := by
  intro x
  cases x with
  | inl a =>
      change Sum.inl (flipThin (flipThin a)) = Sum.inl a
      rw [flipThin_twice]
  | inr a => rfl

lemma flip_tag (x : V) : tag (flipV x) = flipTag (tag x) := by
  cases x <;> rfl

def flipIso : V ≃o V where
  toEquiv := ⟨flipV, flipV, flipV_involutive, flipV_involutive⟩
  map_rel_iff' := by
    intro a b
    change flipV a ≤ flipV b ↔ a ≤ b
    simp only [leV_iff, flip_tag, edge_flip_both,
      flipV_involutive.injective.eq_iff]

lemma flip_point (i : Fin 2) (b s : Bool) :
    flipV (gPoint i b s) = gPoint i (!b) s := by
  change Sum.inl (flipThin (gThin i b s)) = Sum.inl (gThin i (!b) s)
  rw [flip_gThin]

lemma nongadget_fat_image (f : V →o V)
    (hfix : ∀ c : Thin, pinRank c < 20 → f (.inl c) = .inl c)
    (a : Σ j : Fin 16, Fin (size j)) (i : Fin 2) (b s : Bool)
    (he : f (.inr a) = gPoint i b s) : False := by
  obtain ⟨c, hc, hcRank, hno⟩ := no_gadget_leaf_certificate a.1 i b s
  unfold neighbor toNeighbor at hc
  by_cases hs : side (.inr a.1) = true
  · rw [if_pos hs] at hc hno
    have h : (Sum.inl c : V) ≤ .inr a := Or.inr hc
    have h' := f.monotone h
    rw [hfix c hcRank, he] at h'
    exact hno (tagLE_of_le h')
  · rw [if_neg hs] at hc hno
    have h : (Sum.inr a : V) ≤ .inl c := Or.inr hc
    have h' := f.monotone h
    rw [hfix c hcRank, he] at h'
    exact hno (tagLE_of_le h')

lemma flip_commutes (f : V →o V)
    (hfix : ∀ c : Thin, pinRank c < 20 → f (.inl c) = .inl c) :
    Function.Commute (f : V → V) (flipIso : V → V) := by
  classical
  have hfix20 (c : Thin) (hc : before 20 c = true) : f (.inl c) = .inl c :=
    hfix c (of_decide_eq_true hc)
  have hex (i : Fin 2) (b s : Bool) : ∃ c : Bool, f (gPoint i b s) = gPoint i c s := by
    obtain ⟨c, hc⟩ := gadget_pair_certificate i b s _
      (admissible_image f (before 20) hfix20 (gThin i b s))
    exact ⟨c, thin_of_tag_eq hc⟩
  let bits (s : Bool) (i : Fin 2) (b : Bool) : Bool := Classical.choose (hex i b s)
  have hbits (i : Fin 2) (b s : Bool) : f (gPoint i b s) = gPoint i (bits s i b) s :=
    Classical.choose_spec (hex i b s)
  have hpres (i j : Fin 2) (x y : Bool) (h : Bool.xor x y = twisted_sign i j) :
      Bool.xor (bits false i x) (bits true j y) = twisted_sign i j := by
    have hm : gPoint i x false ≤ gPoint j y true := Or.inr ((matching_edge _ _ _ _).mpr h)
    have hm' := f.monotone hm
    rw [hbits, hbits] at hm'
    have hne : gPoint i (bits false i x) false ≠ gPoint j (bits true j y) true := by
      simp [gPoint, gThin]
    exact (matching_edge _ _ _ _).mp (edge_of_le_of_ne hm' hne)
  have hflip := twisted_matchings (bits false) (bits true) hpres
  intro v
  change f (flipV v) = flipV (f v)
  cases v with
  | inl t =>
      rcases classify_thin t with ht | ⟨i, b, h⟩
      · have hft : flipV (.inl t) = .inl t := congrArg Sum.inl (flip_nongadget _ ht)
        rw [hft, hfix t (all_nongadget_rank _ ht), hft]
      · have hpoint : (Sum.inl t : V) = gPoint i b t.2 := congrArg Sum.inl h
        rw [hpoint, flip_point, hbits, hbits, flip_point]
        cases hs : t.2
        · rw [(hflip i b).1]
        · rw [(hflip i b).2]
  | inr a =>
      change f (.inr a) = flipV (f (.inr a))
      cases hf : f (.inr a) with
      | inr q => rfl
      | inl t =>
          rcases classify_thin t with ht | ⟨i, b, h⟩
          · exact congrArg Sum.inl (flip_nongadget _ ht).symm
          · exact (nongadget_fat_image f hfix a i b t.2 (hf.trans (congrArg Sum.inl h))).elim

theorem no_rigid :
    ¬ ∃ f : V →o V, ∀ e : V ≃o V,
      Function.Commute (f : V → V) (e : V → V) → e = OrderIso.refl V := by
  rintro ⟨f, hr⟩
  have he := hr flipIso (flip_commutes f (all_pins_fixed f hr))
  have hp := congrArg (fun e : V ≃o V => e (gPoint 0 false false)) he
  change flipV (gPoint 0 false false) = gPoint 0 false false at hp
  exact (by decide : flipV (gPoint 0 false false) ≠ gPoint 0 false false) hp

universe u

theorem disproof_exact :
    ¬ (∀ (P : Type u) [PartialOrder P] [Finite P],
      ∃ f : P →o P, ∀ e : P ≃o P,
        Function.Commute (f : P → P) (e : P → P) → e = OrderIso.refl P) := by
  intro h
  let q : V ≃o ULift.{u} V :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  obtain ⟨g, hg⟩ := h (ULift.{u} V)
  let f : V →o V :=
    { toFun := fun x => (g (ULift.up x)).down
      monotone' := fun _ _ hxy => g.monotone hxy }
  refine no_rigid ⟨f, ?_⟩
  intro e he
  let E : ULift.{u} V ≃o ULift.{u} V := q.symm.trans (e.trans q)
  have hE : Function.Commute (g : ULift.{u} V → ULift.{u} V)
      (E : ULift.{u} V → ULift.{u} V) := by
    intro x
    rcases x with ⟨x⟩
    change ULift.up (f (e x)) = ULift.up (e (f x))
    exact congrArg ULift.up (he x)
  ext x
  have hp := congrArg (fun r : ULift.{u} V ≃o ULift.{u} V => (r (ULift.up x)).down) (hg E hE)
  exact hp

end RigidPoset373829

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373829.main) :=
  RigidPoset373829.disproof_exact
