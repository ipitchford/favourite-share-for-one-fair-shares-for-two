import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Two EFX agents and an envy-free chooser, for comparative orders

Each agent only compares bundles.  The comparison is total and transitive, no single good is
worse than nothing, and adding the same new good to two bundles does not change their comparison.
Zeros and ties are allowed.  No numbers are assumed to represent the comparison.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFXOrders

variable {M : Type*} [DecidableEq M]

/-! ## Rank functions of strictly monotone cancellative orders (used inside the proof) -/

/-- `v` ranks bundles; every good is strictly better than nothing; common goods cancel. -/
structure Canc (v : Finset M → ℕ) : Prop where
  pos : ∀ g, v ∅ < v {g}
  canc : ∀ g S T, g ∉ S → g ∉ T → (v (insert g S) ≤ v (insert g T) ↔ v S ≤ v T)

section Basic
variable {v : Finset M → ℕ}

lemma canc_union (hv : Canc v) (Z P Q : Finset M) (hP : ∀ g ∈ Z, g ∉ P) (hQ : ∀ g ∈ Z, g ∉ Q) :
    v (Z ∪ P) ≤ v (Z ∪ Q) ↔ v P ≤ v Q := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert x Z _ ih =>
    rw [insert_union, insert_union, hv.canc x _ _ (by grind) (by grind)]
    exact ih (fun g hg => hP g (mem_insert_of_mem hg)) (fun g hg => hQ g (mem_insert_of_mem hg))

lemma lt_insert (hv : Canc v) {x : M} {S : Finset M} (h : x ∉ S) : v S < v (insert x S) := by
  have h1 := canc_union hv S {x} ∅ (by grind) (by simp)
  have h2 := hv.pos x
  have e1 : S ∪ {x} = insert x S := by ext; grind
  rw [e1, union_empty] at h1
  by_contra h3
  exact absurd (h1.1 (not_lt.1 h3)) (not_le.2 h2)

lemma mono (hv : Canc v) {S T : Finset M} (h : S ⊆ T) : v S ≤ v T := by
  have key : ∀ Z : Finset M, v S ≤ v (S ∪ Z) := fun Z => by
    induction Z using Finset.induction_on with
    | empty => simp
    | insert x Z _ ih =>
      by_cases hxS : x ∈ S ∪ Z
      · rwa [union_insert, insert_eq_of_mem hxS]
      · rw [union_insert]; exact ih.trans (lt_insert hv hxS).le
  have := key T
  rwa [union_eq_right.2 h] at this

lemma smono (hv : Canc v) {S T : Finset M} (h : S ⊆ T) {x : M} (hx : x ∈ T) (hxS : x ∉ S) :
    v S < v T := lt_of_lt_of_le (lt_insert hv hxS) (mono hv (insert_subset hx h))

lemma erase_lt (hv : Canc v) {S : Finset M} {x : M} (hx : x ∈ S) : v (S.erase x) < v S :=
  smono hv (erase_subset _ _) hx (notMem_erase _ _)

/-- Two comparisons may be added when the two larger sides are disjoint. -/
lemma add_le (hv : Canc v) {P P' Q Q' S T : Finset M} (h1 : v P ≤ v P') (h2 : v Q ≤ v Q')
    (hd : ∀ g ∈ P', g ∉ Q') (hS : ∀ g ∈ S, g ∈ P ∨ g ∈ Q) (hT : ∀ g, g ∈ P' ∨ g ∈ Q' → g ∈ T) :
    v S ≤ v T := by
  have h2' : v (Q \ P) ≤ v Q' := (mono hv sdiff_subset).trans h2
  set C := Q \ P with hC
  have i1 := (canc_union hv (C \ P') P P' (by grind) (by grind)).2 h1
  have i2 := (canc_union hv (P' \ C) C Q' (by grind) (by grind)).2 h2'
  have e : (C \ P') ∪ P' = (P' \ C) ∪ C := by ext; grind
  rw [e] at i1
  have i3 := (canc_union hv (C ∩ P') _ _ (by grind) (by grind)).2 (i1.trans i2)
  refine (mono hv ?_).trans (i3.trans (mono hv ?_)) <;> intro g hg <;> grind

lemma add_lt (hv : Canc v) {P P' Q Q' S T : Finset M} (h1 : v P < v P') (h2 : v Q ≤ v Q')
    (hd : ∀ g ∈ P', g ∉ Q') (hS : ∀ g ∈ S, g ∈ P ∨ g ∈ Q) (hT : ∀ g, g ∈ P' ∨ g ∈ Q' → g ∈ T) :
    v S < v T := by
  have h2' : v (Q \ P) ≤ v Q' := (mono hv sdiff_subset).trans h2
  set C := Q \ P with hC
  have i1 : v ((C \ P') ∪ P) < v ((C \ P') ∪ P') :=
    not_le.1 fun h => absurd ((canc_union hv (C \ P') P' P (by grind) (by grind)).1 h)
      (not_le.2 h1)
  have i2 := (canc_union hv (P' \ C) C Q' (by grind) (by grind)).2 h2'
  have e : (C \ P') ∪ P' = (P' \ C) ∪ C := by ext; grind
  rw [e] at i1
  have i3 : v ((C ∩ P') ∪ ((C \ P') ∪ P)) < v ((C ∩ P') ∪ ((P' \ C) ∪ Q')) :=
    not_le.1 fun h => absurd ((canc_union hv (C ∩ P') _ _ (by grind) (by grind)).1 h)
      (not_le.2 (i1.trans_le i2))
  refine (mono hv ?_).trans_lt (i3.trans_le (mono hv ?_)) <;> intro g hg <;> grind

/-- Removing a better good leaves a worse bundle. -/
lemma erase_le_erase (hv : Canc v) {S : Finset M} {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    (h : v {x} ≤ v {y}) : v (S.erase y) ≤ v (S.erase x) := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact add_le hv (P := {x}) (P' := {y}) (Q := (S.erase y).erase x) (Q' := (S.erase y).erase x)
      h le_rfl (by grind) (by grind) (by grind)

end Basic

/-- An agent with ranking `v` holding `Y` does not envy `S` after deletion of any good of `S`. -/
def Acc (v : Finset M → ℕ) (Y S : Finset M) : Prop := ∀ g ∈ S, v (S.erase g) ≤ v Y

lemma acc_of_le {v : Finset M → ℕ} (hv : Canc v) {Y S : Finset M} (h : v S ≤ v Y) :
    Acc v Y S := fun _ hg => (erase_lt hv hg).le.trans h

lemma not_acc {v : Finset M → ℕ} (hv : Canc v) {Y S : Finset M} (h : ¬ Acc v Y S) :
    ∃ g ∈ S, v Y < v (S.erase g) ∧ v Y < v S := by
  unfold Acc at h; push Not at h
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, h, h.trans (erase_lt hv hg)⟩

/-- `X, Y, U` divide all the goods. -/
structure Part (X Y U : Finset M) : Prop where
  xy : ∀ g ∈ X, g ∉ Y
  xu : ∀ g ∈ X, g ∉ U
  yu : ∀ g ∈ Y, g ∉ U
  cover : ∀ g, g ∈ X ∨ g ∈ Y ∨ g ∈ U

lemma Part.swap {X Y U : Finset M} (h : Part X Y U) : Part Y X U := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor <;> grind

lemma Part.rot {X Y U : Finset M} (h : Part X Y U) : Part Y U X := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor <;> grind

/-- Good division: `b` accepts `Y`, and `U` is a best part for `u`. -/
structure Good (b u : Finset M → ℕ) (X Y U : Finset M) : Prop where
  part : Part X Y U
  bX : Acc b Y X
  bU : Acc b Y U
  uX : u X ≤ u U
  uY : u Y ≤ u U

/-- Lemma A0: two splits of the same set cannot be compared strictly in both parts. -/
lemma two_splits {v : Finset M → ℕ} (hv : Canc v) {P Q J F C : Finset M} (h1 : Part P Q C)
    (h2 : Part J F C) (hP : v P < v J) (hQ : v Q ≤ v F) : False := by
  have : v (P ∪ Q) < v (P ∪ Q) := add_lt hv hP hQ h2.xy (by grind)
    (by have := h1.cover; have := h2.xu; have := h2.yu; grind)
  exact lt_irrefl _ this

lemma exists_minimal (P : Finset M → Prop) (S : Finset M) (h : P S) :
    ∃ V ⊆ S, P V ∧ ∀ x ∈ V, ¬ P (V.erase x) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hx : ∃ x ∈ S, P (S.erase x)
    · obtain ⟨x, hxS, hP⟩ := hx
      obtain ⟨V, hV, h1, h2⟩ := ih _ (erase_ssubset hxS) hP
      exact ⟨V, hV.trans (erase_subset _ _), h1, h2⟩
    · push Not at hx
      exact ⟨S, Subset.refl _, h, hx⟩

/-- Two-way cut (Lemma 1), with fixed sets `p`, `q` added to the two sides. -/
lemma split {b : Finset M → ℕ} (hb : Canc b) (A p q : Finset M) (hp : ∀ g ∈ A, g ∉ p)
    (hq : ∀ g ∈ A, g ∉ q) (T0 : Finset M) (hT0 : T0 ⊆ A) :
    ∃ T ⊆ A, min (b (p ∪ T0)) (b (q ∪ A \ T0)) ≤ min (b (p ∪ T)) (b (q ∪ A \ T)) ∧
      (∀ y ∈ A \ T, b (q ∪ (A \ T).erase y) ≤ b (p ∪ T)) ∧
      (∀ y ∈ T, b (p ∪ T.erase y) ≤ b (q ∪ A \ T)) := by
  obtain ⟨T, hT, hm⟩ := exists_max_image A.powerset
    (fun T => min (b (p ∪ T)) (b (q ∪ A \ T))) ⟨T0, mem_powerset.2 hT0⟩
  rw [mem_powerset] at hT
  refine ⟨T, hT, hm T0 (mem_powerset.2 hT0), ?_, ?_⟩
  · intro y hy
    by_contra hc
    push Not at hc
    have h1 := hm (insert y T) (mem_powerset.2 (insert_subset (mem_sdiff.1 hy).1 hT))
    have h2 : A \ insert y T = (A \ T).erase y := by ext g; simp; tauto
    have h3 : b (p ∪ T) < b (p ∪ insert y T) :=
      smono hb (x := y) (by grind) (by grind) (by grind)
    simp only [h2] at h1
    have := lt_min h3 hc
    have := (min_le_left (b (p ∪ T)) (b (q ∪ A \ T)))
    omega
  · intro y hy
    by_contra hc
    push Not at hc
    have h1 := hm (T.erase y) (mem_powerset.2 ((erase_subset _ _).trans hT))
    have h3 : b (q ∪ A \ T) < b (q ∪ A \ T.erase y) :=
      smono hb (x := y) (by grind) (by grind) (by grind)
    have := lt_min hc h3
    have := (min_le_right (b (p ∪ T)) (b (q ∪ A \ T)))
    omega

section Existence
variable [Fintype M]

/-- Some good division exists. -/
lemma exists_good {b : Finset M → ℕ} (hb : Canc b) (u : Finset M → ℕ) :
    ∃ X Y U : Finset M, Good b u X Y U := by
  classical
  let N := b univ
  have hN : ∀ S, b S ≤ N := fun S => mono hb (subset_univ S)
  let w : Finset M → ℕ := fun S => 3 ^ (N - b S)
  have hw : ∀ S T, b S < b T → 3 * w T ≤ w S := fun S T h => by
    have := hN T
    change 3 * 3 ^ (N - b T) ≤ 3 ^ (N - b S)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw0 : ∀ S, 0 < w S := fun S => by positivity
  obtain ⟨⟨X, Y, U⟩, hp, hm⟩ := exists_min_image
    (univ.filter fun p : Finset M × Finset M × Finset M => Part p.1 p.2.1 p.2.2)
    (fun p => w p.1 + w p.2.1 + w p.2.2)
    ⟨(∅, ∅, univ), by simp; constructor <;> simp⟩
  simp only [mem_filter, mem_univ, true_and] at hp
  let Q : Finset M → Finset M → Finset M → Prop := fun X Y U => Part X Y U ∧
    ∀ X' Y' U', Part X' Y' U' → w X + w Y + w U ≤ w X' + w Y' + w U'
  have key : ∀ X Y U, Q X Y U → Acc b X Y := by
    rintro X Y U ⟨hP, hQ⟩ g hg
    by_contra hc
    push Not at hc
    have hgX : g ∉ X := fun h => hP.xy g h hg
    have hP' : Part (insert g X) (Y.erase g) U := by
      obtain ⟨h1, h2, h3, h4⟩ := hP
      constructor <;> grind
    have h1 := hQ _ _ _ hP'
    have h2 := hw _ _ hc
    have h3 := hw _ _ (lt_insert hb hgX)
    have := hw0 X
    have := hw0 Y
    omega
  have hQ : Q X Y U := ⟨hp, fun X' Y' U' h => hm (X', Y', U') (by simpa using h)⟩
  have sw : ∀ X Y U, Q X Y U → Q Y X U := fun X Y U h =>
    ⟨h.1.swap, fun X' Y' U' h' => by have := h.2 X' Y' U' h'; omega⟩
  have ro : ∀ X Y U, Q X Y U → Q Y U X := fun X Y U h =>
    ⟨h.1.rot, fun X' Y' U' h' => by have := h.2 X' Y' U' h'; omega⟩
  have fin : ∀ X Y U, Q X Y U → u X ≤ u U → u Y ≤ u U →
      Good b u X Y U := fun X Y U h h1 h2 =>
    ⟨h.1, key _ _ _ (sw _ _ _ h), key _ _ _ (ro _ _ _ h), h1, h2⟩
  by_cases c1 : u X ≤ u U ∧ u Y ≤ u U
  · exact ⟨_, _, _, fin _ _ _ hQ c1.1 c1.2⟩
  by_cases c2 : u Y ≤ u X ∧ u U ≤ u X
  · exact ⟨_, _, _, fin _ _ _ (ro _ _ _ hQ) c2.1 c2.2⟩
  · exact ⟨_, _, _, fin _ _ _ (ro _ _ _ (ro _ _ _ hQ)) (by omega) (by omega)⟩

end Existence

/-! ## Critical sets: `C` is critical if `α < a C`, `α` the best first part of a good division -/

section Critical
variable [Fintype M] {a b u : Finset M → ℕ} {α : ℕ}

/-- Lemma 2. -/
lemma cut (hb : Canc b) (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {Y Z C : Finset M} (hC : α < a C) (hP : Part Y Z C) (hY : Acc b Y C) (hZ : Acc b Z C) :
    ∃ P Q, Good b u P Q C ∧ Good b u Q P C ∧ u P < u C ∧ u Q < u C := by
  obtain ⟨T, hT, h1, h2, h3⟩ := split hb (Y ∪ Z) ∅ ∅ (by simp) (by simp) Y subset_union_left
  have hZe : (Y ∪ Z) \ Y = Z := by have := hP.xy; ext g; grind
  simp only [hZe, empty_union] at h1 h2 h3
  set S := (Y ∪ Z) \ T with hS
  have hP' : Part T S C := by
    obtain ⟨p1, p2, p3, p4⟩ := hP
    constructor <;> grind
  have hm := le_min_iff.1 h1
  have hmin : ∀ g ∈ C, b (C.erase g) ≤ min (b Y) (b Z) := fun g hg => le_min (hY g hg) (hZ g hg)
  have aT : Acc b T C := fun g hg => (hmin g hg).trans hm.1
  have aS : Acc b S C := fun g hg => (hmin g hg).trans hm.2
  have key : ∀ P Q, Part P Q C → Acc b P Q → Acc b Q P → Acc b P C → Acc b Q C →
      u P < u C := by
    intro P Q hp h1 h2 h3 h4
    by_contra hc
    push Not at hc
    rcases le_total (u P) (u Q) with h | h
    · have := hmax C P Q ⟨hp.rot.rot, h3, h1, hc.trans h, h⟩
      omega
    · have := hmax C Q P ⟨hp.swap.rot.rot, h4, h2, hc, h⟩
      omega
  have k1 := key T S hP' h2 h3 aT aS
  have k2 := key S T hP'.swap h3 h2 aS aT
  exact ⟨T, S, ⟨hP', h3, aS, k1.le, k2.le⟩, ⟨hP'.swap, h2, aT, k2.le, k1.le⟩, k1, k2⟩

/-- No split of the complement of `C` has two parts at least as good as `C`. -/
def Cut (u : Finset M → ℕ) (C : Finset M) : Prop :=
  ∀ X Y, Part X Y C → u C ≤ u X → u Y < u C

lemma cut_of {P Q C : Finset M} (hu : Canc u) (hP : Part P Q C) (h1 : u P < u C)
    (h2 : u Q < u C) : Cut u C := fun X Y hXY hX => by
  by_contra h
  exact two_splits hu hP hXY (by omega) (by omega)

/-- Lemma 3. -/
lemma third (hb : Canc b) (hu : Canc u) (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {Y X C : Finset M} (hC : α < a C) (hP : Part Y X C) (hX : Acc b X C) :
    Cut u C ∨ u Y ≤ u X := by
  by_cases hY : Acc b Y C
  · obtain ⟨P, Q, g, _, h1, h2⟩ := cut hb hmax hC hP hY hX
    exact Or.inl (cut_of hu g.part h1 h2)
  · obtain ⟨g, hg, h, -⟩ := not_acc hb hY
    have hXY : Acc b X Y := acc_of_le hb (h.le.trans (hX g hg))
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    by_cases hCY : u C ≤ u Y
    · have := hmax C X Y ⟨hP.rot.swap, hX, hXY, hCY, hc2.le⟩
      omega
    · exact hc1 (cut_of hu hP (by omega) (by omega))

/-- The contradiction (*) of Section 6. -/
lemma star (hb : Canc b) (hu : Canc u) (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {Y Z C : Finset M} (hC : α < a C) (hP : Part Y Z C) (hY : Acc b Y C) (hZ : Acc b Z C)
    (hYZ : Acc b Y Z) (huZ : u C ≤ u Z) : False := by
  obtain ⟨P, Q, g, _, h1, h2⟩ := cut hb hmax hC hP hY hZ
  have := cut_of hu g.part h1 h2 Z Y hP.swap huZ
  have := hmax C Y Z ⟨hP.rot.rot, hY, hYZ, huZ, by omega⟩
  omega

/-- The balanced cut of Section 2. -/
lemma bal (ha : Canc a) (hb : Canc b) (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {A F D V : Finset M} (hP : Part A F D) (hA : α ≤ a A) (hD : α < a D)
    (hVF : V ⊆ F) (hne : ∃ x ∈ F, x ∉ V) (hbV : b D ≤ b V) (hmin : Acc b D V) :
    ∃ Y Z, Part Y Z D ∧ Acc b Y D ∧ Acc b Z D := by
  have hP' : Part (A ∪ (F \ V)) V D := by
    obtain ⟨p1, p2, p3, p4⟩ := hP
    constructor <;> grind
  refine ⟨A ∪ (F \ V), V, hP', ?_, acc_of_le hb hbV⟩
  by_contra h
  obtain ⟨g, hg, -, hlt⟩ := not_acc hb h
  obtain ⟨x, hx, hxV⟩ := hne
  have e1 : a A < a (A ∪ (F \ V)) :=
    smono ha (x := x) subset_union_left (by grind) (by have := hP.xy; grind)
  set Y := A ∪ (F \ V)
  have c1 : Acc b V Y := acc_of_le hb (by omega)
  have c2 : Acc b V D := acc_of_le hb hbV
  have c3 : Acc b D Y := acc_of_le hb (by omega)
  have top1 : u Y ≤ u D → u V ≤ u D → False := fun h1 h2 => by
    have := hmax Y V D ⟨hP', c1, c2, h1, h2⟩
    omega
  have top2 : u Y ≤ u V → u D ≤ u V → False := fun h1 h2 => by
    have := hmax Y D V ⟨hP'.swap.rot, c3, hmin, h1, h2⟩
    omega
  have top3 : u D ≤ u Y → u V ≤ u Y → False := fun h1 h2 => by
    have := hmax D V Y ⟨hP'.rot.swap, c2, c1, h1, h2⟩
    omega
  by_cases h1 : u Y ≤ u D ∧ u V ≤ u D
  · exact top1 h1.1 h1.2
  by_cases h2 : u Y ≤ u V ∧ u D ≤ u V
  · exact top2 h2.1 h2.2
  · exact top3 (by omega) (by omega)

/-- Balanced cut when `D` is critical inside `U` minus a good. -/
lemma balU (ha : Canc a) (hb : Canc b) (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {A B U D : Finset M} (hG : Good b u A B U) (hA : α ≤ a A) (hD : α < a D)
    {g : M} (hg : g ∈ U) (hDU : D ⊆ U.erase g) :
    ∃ Y Z, Part Y Z D ∧ Acc b Y D ∧ Acc b Z D := by
  have h1 := hG.bU g hg
  have h3 := mono hb hDU
  obtain ⟨V, hV, h4, h5⟩ := exists_minimal (fun S => b D ≤ b S) B (h3.trans h1)
  have hP : Part A (B ∪ (U \ D)) D := by
    obtain ⟨p1, p2, p3, p4⟩ := hG.part
    constructor <;> grind
  refine bal ha hb hmax hP hA hD (hV.trans subset_union_left) ⟨g, ?_, ?_⟩ h4 ?_
  · grind
  · have := hG.part.yu; grind
  · exact fun x hx => (not_le.1 (h5 x hx)).le

/-- Section 4: `F` cannot be made cheaper for `b`, so `J = A`. -/
lemma stage4 (ha : Canc a) (hb : Canc b) (hu : Canc u)
    (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {A F D : Finset M} (hA : α ≤ a A) (hD : α < a D)
    (hc : ∀ X Y, Good b u X Y D → a X < α) (hcut : Cut u D)
    (hP : Part A F D) (h1 : Acc b F A) (h2 : Acc b F D) :
    u D < u F ∧ ¬ (Acc b A F ∧ Acc b A D) ∧
      ∀ g ∈ F, ¬ (Acc b (F.erase g) (insert g A) ∧ Acc b (F.erase g) D) ∧
        u (F.erase g) ≤ u D := by
  classical
  obtain ⟨⟨J, F'⟩, hp, hm⟩ := exists_min_image
    (univ.filter fun p : Finset M × Finset M =>
      Part p.1 p.2 D ∧ A ⊆ p.1 ∧ Acc b p.2 p.1 ∧ Acc b p.2 D) (fun p => b p.2)
    ⟨(A, F), by simpa using ⟨hP, h1, h2⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨hPJ, hAJ, j1, j2⟩ := hp
  have hm' : ∀ J' F'', Part J' F'' D → A ⊆ J' → Acc b F'' J' → Acc b F'' D →
      b F' ≤ b F'' := fun J' F'' q1 q2 q3 q4 =>
    hm (J', F'') (by simpa using ⟨q1, q2, q3, q4⟩)
  have hJa := mono ha hAJ
  -- (4.1)
  have f1 : u D < u F' := by
    by_contra hcon
    push Not at hcon
    rcases le_total (u J) (u D) with h | h
    · have := hc J F' ⟨hPJ, j1, j2, h, hcon⟩
      omega
    · have := hmax D F' J ⟨hPJ.rot.swap, j2, j1, h, hcon.trans h⟩
      omega
  have f1' : u J < u D := hcut F' J hPJ.swap f1.le
  -- (4.2)
  have f2 : ¬ (Acc b J F' ∧ Acc b J D) := fun ⟨q1, q2⟩ => by
    have := hmax D J F' ⟨hPJ.rot.rot, q2, q1, f1.le, by omega⟩
    omega
  -- (4.3)
  have f3 : ∀ g ∈ F', ¬ (Acc b (F'.erase g) (insert g J) ∧ Acc b (F'.erase g) D) ∧
      u (F'.erase g) ≤ u D := by
    intro g hg
    have hgJ : g ∉ J := fun h => hPJ.xy g h hg
    have hPg : Part (insert g J) (F'.erase g) D := by
      obtain ⟨p1, p2, p3, p4⟩ := hPJ
      constructor <;> grind
    have n : ¬ (Acc b (F'.erase g) (insert g J) ∧ Acc b (F'.erase g) D) := fun ⟨q1, q2⟩ => by
      have := hm' _ _ hPg (hAJ.trans (subset_insert _ _)) q1 q2
      have := erase_lt hb hg
      omega
    refine ⟨n, ?_⟩
    by_contra hcon
    push Not at hcon
    have k1 := hcut _ _ hPg.swap hcon.le
    have k2 := lt_insert ha hgJ
    by_cases r1 : b (insert g J) ≤ b (F'.erase g) ∧ b D ≤ b (F'.erase g)
    · exact n ⟨acc_of_le hb r1.1, acc_of_le hb r1.2⟩
    by_cases r2 : b D ≤ b (insert g J)
    · have := hmax D (insert g J) (F'.erase g) ⟨hPg.rot.rot, acc_of_le hb r2,
        acc_of_le hb (by omega), by omega, by omega⟩
      omega
    · have := hmax (insert g J) D (F'.erase g) ⟨hPg.swap.rot,
        acc_of_le hb (by omega), acc_of_le hb (by omega), by omega, by omega⟩
      omega
  -- `J = A`
  have hJA : J = A := by
    by_contra hne
    obtain ⟨x, hxJ, hxA⟩ := exists_of_ssubset (hAJ.ssubset_of_ne (Ne.symm hne))
    have c0 : α < a J := lt_of_le_of_lt hA (smono ha hAJ hxJ hxA)
    have hFne : F'.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      have := mono hu (empty_subset D)
      omega
    obtain ⟨e, heF, hemin⟩ := exists_min_image F' (fun g => b {g}) hFne
    have v4 := (f3 e heF).2
    have heD : e ∉ D := hPJ.yu e heF
    have n1 : ¬ Acc b (F'.erase e) J := fun h => by
      have hPV : Part (insert e D) (F'.erase e) J := by
        obtain ⟨p1, p2, p3, p4⟩ := hPJ
        constructor <;> grind
      rcases third hb hu hmax c0 hPV h with h | h
      · have := h D F' hPJ.rot.swap f1'.le
        omega
      · have := lt_insert hu heD
        omega
    have n2 : ¬ Acc b D J := fun h => by
      rcases third hb hu hmax c0 hPJ.rot h with h | h
      · have := h D F' hPJ.rot.swap f1'.le
        omega
      · omega
    obtain ⟨g1, _, -, m1⟩ := not_acc hb n1
    obtain ⟨g2, _, -, m2⟩ := not_acc hb n2
    exact f2 ⟨fun f hf => (erase_le_erase hb heF hf (hemin f hf)).trans m1.le,
      acc_of_le hb m2.le⟩
  subst hJA
  have hF : F' = F := by
    ext x
    have := hP.cover x; have := hPJ.cover x
    have := hP.xy x; have := hP.yu x; have := hPJ.xy x; have := hPJ.yu x
    tauto
  subst hF
  exact ⟨f1, f2, f3⟩

set_option maxHeartbeats 4000000 in
/-- Sections 5-8: the final contradiction. -/
lemma stage5 (ha : Canc a) (hb : Canc b) (hu : Canc u)
    (hmax : ∀ X Y U, Good b u X Y U → a X ≤ α)
    {A B W D : Finset M} (hA : α = a A) {h : M} (hhD : h ∈ D)
    (hG : Good b u A B (D ∪ W)) (hDW : ∀ g ∈ D, g ∉ W) (hW : W.Nonempty)
    (hUmin : ∀ B' U', Good b u A B' U' → (D ∪ W).card ≤ U'.card)
    (hD : α < a D)
    (hc : ∀ X Y, Good b u X Y D → a X < a (D.erase h)) (hcut : Cut u D)
    (f1 : u D < u (B ∪ W)) (f2 : ¬ (Acc b A (B ∪ W) ∧ Acc b A D))
    (f3 : ∀ g ∈ B ∪ W, ¬ (Acc b ((B ∪ W).erase g) (insert g A) ∧ Acc b ((B ∪ W).erase g) D) ∧
        u ((B ∪ W).erase g) ≤ u D) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := hG.part
  have pAB : ∀ g ∈ A, g ∉ B := p1
  have pAD : ∀ g ∈ A, g ∉ D := fun g h1 h2 => p2 g h1 (mem_union_left _ h2)
  have pAW : ∀ g ∈ A, g ∉ W := fun g h1 h2 => p2 g h1 (mem_union_right _ h2)
  have pBD : ∀ g ∈ B, g ∉ D := fun g h1 h2 => p3 g h1 (mem_union_left _ h2)
  have pBW : ∀ g ∈ B, g ∉ W := fun g h1 h2 => p3 g h1 (mem_union_right _ h2)
  have pc : ∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ D ∨ g ∈ W := fun g => by
    have := p4 g; rw [mem_union] at this; exact this
  clear p1 p2 p3 p4
  have gU := hG.bU
  have gA := hG.bX
  obtain ⟨w0, hw0⟩ := hW
  obtain ⟨e, heF, hemin⟩ := exists_min_image (B ∪ W) (fun g => b {g}) ⟨w0, mem_union_right _ hw0⟩
  have hew : b {e} ≤ b {w0} := hemin _ (mem_union_right _ hw0)
  have hVdef : ∀ g, g ∈ (B ∪ W).erase e ↔ g ≠ e ∧ (g ∈ B ∨ g ∈ W) := by simp
  set V := (B ∪ W).erase e with hV
  have hVmin : ∀ y ∈ B ∪ W, b ((B ∪ W).erase y) ≤ b V := fun y hy =>
    erase_le_erase hb heF hy (hemin y hy)
  -- (5.1)
  have bBD : b D ≤ b B := (mono hb (by grind)).trans (gU w0 (mem_union_right _ hw0))
  have bVB : b B ≤ b V := (mono hb (by grind)).trans (hVmin w0 (mem_union_right _ hw0))
  have fe := f3 e heF
  rw [← hV] at fe
  have eA : e ∉ A := fun h' => by
    rcases mem_union.1 heF with h2 | h2
    · exact pAB e h' h2
    · exact pAW e h' h2
  -- (5.2)
  have bAV : b A < b V := by
    by_contra hcon
    push Not at hcon
    exact f2 ⟨fun x hx => (hVmin x hx).trans hcon, acc_of_le hb (by omega)⟩
  -- (5.3)
  obtain ⟨y0, hy0, by0⟩ : ∃ y ∈ A, b V < b ({e} ∪ A.erase y) := by
    have : ¬ Acc b V (insert e A) := fun h' => fe.1 ⟨h', acc_of_le hb (by omega)⟩
    obtain ⟨y, hy, h', -⟩ := not_acc hb this
    by_cases hye : y = e
    · rw [hye, erase_insert eA] at h'; omega
    · refine ⟨y, by grind, ?_⟩
      have : (insert e A).erase y = {e} ∪ A.erase y := by ext; grind
      rwa [this] at h'
  have dAV : ∀ g ∈ A, g ∉ V := by grind
  obtain ⟨T, hTA, -, s1, s2⟩ := split hb A V {e} dAV (by grind) ∅ (empty_subset _)
  have hTne : T.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hT
    have k1 := s1 y0 (by simp [hT, hy0])
    simp only [hT, sdiff_empty, union_empty] at k1
    omega
  obtain ⟨t, ht⟩ := hTne
  have s2t := s2 t ht
  have mA1 : ∀ g, g ∈ A \ T ↔ g ∈ A ∧ g ∉ T := by simp
  set A1 := A \ T with hA1
  have eE : {e} ∪ A1 = insert e A1 := rfl
  rw [eE] at s2t
  have bt : b {t} ≤ b T := mono hb (by grind)
  have eA1 : e ∉ A1 := fun h' => eA (mem_sdiff.1 h').1
  -- (5.6), (5.7)
  have bTe : b T < b {e} := by
    have i1 : b (A1 ∪ {t}) < b V := (mono hb (by grind)).trans_lt bAV
    have i2 : b A < b (V ∪ T.erase t) :=
      add_lt hb i1 (le_refl (b (T.erase t))) (by grind) (by grind) (by grind)
    by_contra hcon
    push Not at hcon
    have i3 : b (insert e A1) ≤ b A :=
      add_le hb hcon (le_refl (b A1)) (by grind) (by grind) (by grind)
    omega
  have b57 : b V ≤ b (insert e A1) := (mono hb subset_union_left).trans s2t
  have hP1 : Part (insert e A1) (V ∪ T) D := by constructor <;> grind
  have q1 : Acc b (V ∪ T) (insert e A1) := by
    intro y hy
    by_cases hye : y = e
    · rw [hye, erase_insert eA1]
      exact (mono hb sdiff_subset).trans (bAV.le.trans (mono hb subset_union_left))
    · have := s1 y (by grind)
      have e1 : (insert e A1).erase y = {e} ∪ A1.erase y := by ext; grind
      rwa [e1]
  have q2 : Acc b (insert e A1) (V ∪ T) := by
    have hy1 : ∀ y ∈ T, b ((V ∪ T).erase y) ≤ b (insert e A1) := fun y hy => by
      have e1 : (V ∪ T).erase y = V ∪ T.erase y := by ext; grind
      rw [e1]; exact s2 y hy
    intro y hy
    rcases mem_union.1 hy with hy' | hy'
    · have := hemin y (mem_of_mem_erase hy')
      exact (erase_le_erase hb (mem_union_right _ ht) hy (by omega)).trans (hy1 t ht)
    · exact hy1 y hy'
  have bVT : b V ≤ b (V ∪ T) := mono hb subset_union_left
  have q3 : Acc b (V ∪ T) D := acc_of_le hb (by omega)
  have q4 : Acc b (insert e A1) D := acc_of_le hb (by omega)
  have u1 : u (V ∪ T) < u D := by
    by_contra hcon
    push Not at hcon
    have := hcut _ _ hP1.swap hcon
    have := hmax D (insert e A1) (V ∪ T) ⟨hP1.rot.rot, q4, q2, hcon, by omega⟩
    omega
  have u2 : u (insert e A1) < u D := by
    by_contra hcon
    push Not at hcon
    have := hcut _ _ hP1 hcon
    have := hmax D (V ∪ T) (insert e A1) ⟨hP1.rot.swap, q3, q1, hcon, by omega⟩
    omega
  have a1 := hc _ _ ⟨hP1, q1, q3, u2.le, u1.le⟩
  have mD0 : ∀ g, g ∈ D.erase h ↔ g ≠ h ∧ g ∈ D := by simp
  set D0 := D.erase h with hD0
  have hC : α < a (D0 ∪ T) := by
    rw [hA]
    exact add_lt ha ((lt_insert ha eA1).trans a1) (le_refl (a T)) (by grind) (by grind) (by grind)
  -- (5.9)
  have gh : b (D0 ∪ W) ≤ b B := by
    have := gU h (mem_union_left _ hhD)
    have e1 : (D ∪ W).erase h = D0 ∪ W := by have := hDW h hhD; ext; grind
    rwa [e1] at this
  have bCB : b (D0 ∪ T) < b B := by
    refine lt_of_lt_of_le ?_ gh
    exact add_lt hb (lt_of_lt_of_le bTe hew) (le_refl (b D0)) (by grind) (by grind) (by grind)
  -- Section 6
  have hAF : Part A (B ∪ W) D := by constructor <;> grind
  have hhB : h ∉ B := fun h' => pBD h h' hhD
  have hhA : h ∉ A := fun h' => pAD h h' hhD
  have hhW : h ∉ W := hDW h hhD
  have key6 : u B ≤ u D0 → u W < u {h} → False := fun h1 h2 => by
    have : u (B ∪ W) < u D := add_lt hu h2 h1 (by grind) (by grind) (by grind)
    omega
  have u62 : u (D0 ∪ W) < u (insert h B) := by
    by_contra hcon
    push Not at hcon
    have hP2 : Part A (insert h B) (D0 ∪ W) := by constructor <;> grind
    have uAD := hcut _ _ hAF.swap f1.le
    have uA : u A ≤ u (D0 ∪ W) := by
      by_contra h'
      push Not at h'
      refine key6 ?_ ?_
      · by_contra h1
        push Not at h1
        have : u D < u (insert h B) :=
          add_lt hu h1 (le_refl (u {h})) (by grind) (by grind) (by grind)
        omega
      · by_contra h1
        push Not at h1
        have : u D ≤ u (D0 ∪ W) :=
          add_le hu h1 (le_refl (u D0)) (by grind) (by grind) (by grind)
        omega
    have hB' : b B ≤ b (insert h B) := mono hb (subset_insert _ _)
    have := hUmin (insert h B) (D0 ∪ W) ⟨hP2, fun x hx => (gA x hx).trans hB',
      acc_of_le hb (by omega), uA, hcon⟩
    have e2 : D0 ∪ W = (D ∪ W).erase h := by ext g; grind
    rw [e2] at this
    have := card_erase_lt_of_mem (mem_union_left W hhD)
    omega
  have u63 : u D0 < u B := by
    by_contra h1
    push Not at h1
    refine key6 h1 ?_
    by_contra h2
    push Not at h2
    have : u (insert h B) ≤ u (D0 ∪ W) := add_le hu h2 h1 (by grind) (by grind) (by grind)
    omega
  have u64 : u T < u {e} := by
    by_contra h1
    push Not at h1
    have : u (B ∪ W) ≤ u (V ∪ T) :=
      add_le hu h1 (le_refl (u V)) (by grind) (by grind) (by grind)
    omega
  rcases mem_union.1 heF with heB | heW
  · -- Section 8, `e ∈ B`
    have bAW : b (insert e A1) ≤ b (A1 ∪ W) :=
      add_le hb hew (le_refl (b A1)) (by grind) (by grind) (by grind)
    have u81 : u T ≤ u {h} := by
      by_contra hcon
      push Not at hcon
      have hP3 : Part D (A1 ∪ W) (T ∪ B) := by constructor <;> grind
      have i1 : u D < u (T ∪ B) := add_lt hu hcon u63.le (by grind) (by grind) (by grind)
      have hcu := hcut (T ∪ B) (A1 ∪ W) hP3.rot.swap i1.le
      have hy1 : ∀ y ∈ T, b ((T ∪ B).erase y) ≤ b (A1 ∪ W) := fun y hy => by
        have i2 : b ((T ∪ B).erase y) ≤ b (V ∪ T.erase y) :=
          add_le hb bVB (le_refl (b (T.erase y))) (by grind) (by grind) (by grind)
        exact i2.trans ((s2 y hy).trans bAW)
      have := hmax D (A1 ∪ W) (T ∪ B) ⟨hP3, acc_of_le hb (by omega),
        fun y hy => by
          rcases mem_union.1 hy with hy' | hy'
          · exact hy1 y hy'
          · have := hemin y (mem_union_left _ hy')
            exact (erase_le_erase hb (mem_union_left _ ht) hy (by omega)).trans (hy1 t ht),
        i1.le, by omega⟩
      omega
    rcases le_or_gt (b {h}) (b {e}) with hbe | hbe
    · have hP4 : Part (A1 ∪ W) (insert h B) (D0 ∪ T) := by constructor <;> grind
      have i1 : b B ≤ b (insert h B) := mono hb (subset_insert _ _)
      refine star hb hu hmax hC hP4 (acc_of_le hb (by omega)) (acc_of_le hb (by omega)) ?_
        (add_le hu u81 u63.le (by grind) (by grind) (by grind))
      intro y hy
      have i2 : b {h} ≤ b {y} := by
        rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact hbe.trans (hemin y (mem_union_left _ hy))
      have i3 := erase_le_erase hb (mem_insert_self h B) hy i2
      rw [erase_insert hhB] at i3
      omega
    · have hP4 : Part (insert h A1) (B ∪ W) (D0 ∪ T) := by constructor <;> grind
      have i1 : b (insert e A1) ≤ b (insert h A1) :=
        add_le hb hbe.le (le_refl (b A1)) (by grind) (by grind) (by grind)
      have i2 : b B ≤ b (B ∪ W) := mono hb subset_union_left
      have i3 : u (D0 ∪ T) ≤ u D :=
        add_le hu u81 (le_refl (u D0)) (by grind) (by grind) (by grind)
      exact star hb hu hmax hC hP4 (acc_of_le hb (by omega)) (acc_of_le hb (by omega))
        (fun y hy => (hVmin y hy).trans (by omega)) (by omega)
  · -- Section 7, `e ∈ W`
    have eB : e ∉ B := fun h' => pBW e h' heW
    have mW1 : ∀ g, g ∈ W.erase e ↔ g ≠ e ∧ g ∈ W := by simp
    set W1 := W.erase e
    rcases lt_or_ge (b {h}) (b {e}) with hbe | hbe
    · have hP4 : Part ((D0 ∪ T) ∪ W1) (insert e A1) (insert h B) := by
        constructor <;> grind
      have i1 : b ((D0 ∪ T) ∪ W1) < b (D0 ∪ W) :=
        add_lt hb bTe (le_refl (b (D0 ∪ W1))) (by grind) (by grind) (by grind)
      have i2 : u ((D0 ∪ T) ∪ W1) < u (D0 ∪ W) :=
        add_lt hu u64 (le_refl (u (D0 ∪ W1))) (by grind) (by grind) (by grind)
      have i3 : u D < u (insert h B) :=
        add_lt hu u63 (le_refl (u {h})) (by grind) (by grind) (by grind)
      have := hmax _ _ _ ⟨hP4, acc_of_le hb (by omega),
        fun y hy => by
          have i4 : b {h} ≤ b {y} := by
            rcases mem_insert.1 hy with rfl | hy
            · exact le_rfl
            · exact hbe.le.trans (hemin y (mem_union_left _ hy))
          have i5 := erase_le_erase hb (mem_insert_self h B) hy i4
          rw [erase_insert hhB] at i5
          omega,
        by omega, by omega⟩
      have := mono ha (subset_union_left (s₁ := D0 ∪ T) (s₂ := W1))
      omega
    · have hP4 : Part (insert h A1 ∪ W1) (insert e B) (D0 ∪ T) := by
        constructor <;> grind
      have i1 : b (insert e A1) ≤ b (insert h A1 ∪ W1) :=
        add_le hb hbe (le_refl (b A1)) (by grind) (by grind) (by grind)
      have i2 : b B ≤ b (insert e B) := mono hb (subset_insert _ _)
      refine star hb hu hmax hC hP4 (acc_of_le hb (by omega)) (acc_of_le hb (by omega)) ?_
        (add_le hu u64.le u63.le (by grind) (by grind) (by grind))
      intro y hy
      have i4 : b {e} ≤ b {y} := by
        rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact hemin y (mem_union_left _ hy)
      have i5 := erase_le_erase hb (mem_insert_self e B) hy i4
      rw [erase_insert eB] at i5
      omega

end Critical

/-! ## The theorem for strictly monotone cancellative rankings -/

section Main
variable [Fintype M]

theorem strict_case {a b u : Finset M → ℕ} (ha : Canc a) (hb : Canc b) (hu : Canc u) :
    ∃ X Y U : Finset M, Good b u X Y U ∧ Acc a X Y ∧ Acc a X U := by
  classical
  by_contra hF
  push Not at hF
  -- `A` is best for `a` among first parts of good divisions
  obtain ⟨A, hA', hAm⟩ := exists_max_image (univ.filter fun X => ∃ Y U, Good b u X Y U) a (by
      obtain ⟨X, Y, U, h⟩ := exists_good hb u
      exact ⟨X, by simpa using ⟨Y, U, h⟩⟩)
  simp only [mem_filter, mem_univ, true_and] at hA' hAm
  have hmax : ∀ X Y U, Good b u X Y U → a X ≤ a A := fun X Y U h => hAm X ⟨Y, U, h⟩
  -- `U` has the fewest goods
  obtain ⟨⟨B, U⟩, hBU, hUm⟩ := exists_min_image
    (univ.filter fun p : Finset M × Finset M => Good b u A p.1 p.2) (fun p => p.2.card) (by
      obtain ⟨Y, U, h⟩ := hA'
      exact ⟨(Y, U), by simpa using h⟩)
  simp only [mem_filter, mem_univ, true_and] at hBU
  have hUmin : ∀ B' U', Good b u A B' U' → U.card ≤ U'.card := fun B' U' h =>
    hUm (B', U') (by simpa using h)
  -- a minimal critical subset
  have crit : ∀ H : Finset M, ¬ Acc a A H → ∃ g ∈ H, ∃ D ⊆ H.erase g, a A < a D ∧ Acc a A D := by
    intro H hH
    obtain ⟨g, hg, h1, -⟩ := not_acc ha hH
    obtain ⟨D, hD, h3, h4⟩ := exists_minimal (fun S => a A < a S) (H.erase g) h1
    exact ⟨g, hg, D, hD, h3, fun d hd => not_lt.1 (h4 d hd)⟩
  -- Section 3: a critical `D` with a balanced cut gives everything but claim c
  have sec3 : ∀ D, a A < a D → (∃ Y Z, Part Y Z D ∧ Acc b Y D ∧ Acc b Z D) →
      ∃ h ∈ D, (∀ X Y, Good b u X Y D → a X < a (D.erase h)) ∧ Cut u D := by
    intro D hD ⟨Y, Z, hP, hY, hZ⟩
    obtain ⟨P, Q, g1, g2, h1, h2⟩ := cut hb hmax hD hP hY hZ
    have hDne : D.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      have := mono ha (empty_subset A)
      omega
    obtain ⟨h, hh, hhm⟩ := exists_min_image D (fun g => a {g}) hDne
    refine ⟨h, hh, ?_, cut_of hu g1.part h1 h2⟩
    obtain ⟨X, hX, hXm⟩ := exists_max_image (univ.filter fun X => ∃ Y, Good b u X Y D) a
      ⟨P, by simpa using ⟨Q, g1⟩⟩
    simp only [mem_filter, mem_univ, true_and] at hX hXm
    obtain ⟨Y', hG⟩ := hX
    intro X' Y'' hG'
    refine lt_of_le_of_lt (hXm X' ⟨_, hG'⟩) ?_
    by_contra hcon
    push Not at hcon
    refine hF X Y' D hG (acc_of_le ha ?_)
      (fun d hd => (erase_le_erase ha hh hd (hhm d hd)).trans hcon)
    by_contra hcon'
    push Not at hcon'
    have m1 := hXm P ⟨_, g1⟩
    have m2 := hXm Q ⟨_, g2⟩
    exact two_splits ha g2.part hG.part.swap (by omega) m1
  by_cases hAU : Acc a A U
  · -- `H = B`
    have hAB : ¬ Acc a A B := fun h => hF A B U hBU h hAU
    obtain ⟨g, hg, D, hDB, hD, hDm⟩ := crit B hAB
    obtain ⟨p1, p2, p3, p4⟩ := hBU.part
    have hDB' : D ⊆ B := hDB.trans (erase_subset _ _)
    have hgD : g ∉ D := fun h => by simpa using hDB h
    have hP : Part A (U ∪ (B \ D)) D := by constructor <;> grind
    have uF : u U ≤ u (U ∪ (B \ D)) := mono hu subset_union_left
    have uDB : u D < u B := smono hu hDB' hg hgD
    have uUB := hBU.uY
    have uUA := hBU.uX
    set F := U ∪ (B \ D) with hFdef
    by_cases hI : Acc b D A ∧ Acc b D F
    · -- Case I
      have hG : Good b u A D F := ⟨hP.swap.rot, hI.1, hI.2, by omega, by omega⟩
      have h1 : ¬ Acc a A F := hF A D F hG hDm
      obtain ⟨g', hg', D', hD'F, hD', hDm'⟩ := crit F h1
      obtain ⟨Y, Z, q1, q2, q3⟩ := balU ha hb hmax hG le_rfl hD' hg' hD'F
      obtain ⟨P, Q, g1, g2, -, -⟩ := cut hb hmax hD' q1 q2 q3
      have m1 := hmax _ _ _ g1
      have m2 := hmax _ _ _ g2
      -- `A` and `D` lie in the complement of `D'`
      have hPc := g1.part.cover
      have hPx := hP.xu
      have k1 := hP.xy
      have k2 := hP.yu
      have : a (P ∪ Q) < a (P ∪ Q) :=
        add_lt ha (P := Q) (P' := D) (Q := P) (Q' := A) (by omega) m1 (by grind) (by grind)
          (fun z hz => by have := @hD'F z; have := hPc z; have := k1 z; have := k2 z; grind)
      omega
    · -- `b` accepts `F` in `(A, D, F)`
      have n1 : ¬ (Acc b A D ∧ Acc b A F) := fun ⟨h1, h2⟩ => by
        have := hmax D A F ⟨hP.rot.rot, h1, h2, by omega, by omega⟩
        omega
      have hFF : b A ≤ b F ∧ b D ≤ b F := by
        rcases le_total (b A) (b D) with h' | h'
        · by_contra h
          exact hI ⟨acc_of_le hb h', acc_of_le hb (by omega)⟩
        · by_contra h
          exact n1 ⟨acc_of_le hb h', acc_of_le hb (by omega)⟩
      obtain ⟨x, hx, hbx⟩ : ∃ x ∈ F, b D < b (F.erase x) := by
        by_contra h
        push Not at h
        have : ¬ Acc b D A := fun h' => hI ⟨h', h⟩
        obtain ⟨y, hy, -, h2⟩ := not_acc hb this
        exact n1 ⟨acc_of_le hb h2.le, fun z hz => (h z hz).trans h2.le⟩
      obtain ⟨V, hV, h4, h5⟩ := exists_minimal (fun S => b D ≤ b S) (F.erase x) hbx.le
      have hbal := bal ha hb hmax hP le_rfl hD (hV.trans (erase_subset _ _))
        ⟨x, hx, fun h => by simpa using hV h⟩ h4 (fun y hy => (not_le.1 (h5 y hy)).le)
      obtain ⟨h, hh, hc, hcut⟩ := sec3 D hD hbal
      have hθ := hDm h hh
      have st := stage4 ha hb hu hmax le_rfl hD
        (fun X Y hG => lt_of_lt_of_le (hc X Y hG) hθ) hcut hP
        (acc_of_le hb hFF.1) (acc_of_le hb hFF.2)
      have hgF : g ∈ F := by grind
      have k1 := (st.2.2 g hgF).2
      have k2 : u U ≤ u (F.erase g) := mono hu (by
        intro z hz
        have := p3 g hg
        grind)
      omega
  · -- `H = U`
    obtain ⟨g, hg, D, hDU, hD, hDm⟩ := crit U hAU
    obtain ⟨h, hh, hc, hcut⟩ := sec3 D hD (balU ha hb hmax hBU le_rfl hD hg hDU)
    have hθ := hDm h hh
    have hDU' : D ⊆ U := hDU.trans (erase_subset _ _)
    have hgD : g ∉ D := fun h => by simpa using hDU h
    have hUe : D ∪ (U \ D) = U := union_sdiff_of_subset hDU'
    have hP : Part A (B ∪ (U \ D)) D := by
      obtain ⟨p1, p2, p3, p4⟩ := hBU.part
      constructor <;> grind
    have k0 : b B ≤ b (B ∪ (U \ D)) := mono hb subset_union_left
    have k1 := hBU.bU g hg
    have k3 := mono hb hDU
    obtain ⟨f1, f2, f3⟩ := stage4 ha hb hu hmax le_rfl hD
      (fun X Y hG => lt_of_lt_of_le (hc X Y hG) hθ) hcut hP
      (fun x hx => (hBU.bX x hx).trans k0) (acc_of_le hb (by omega))
    exact stage5 (W := U \ D) ha hb hu hmax rfl hh (by rw [hUe]; exact hBU)
      (fun x hx => by simp [hx]) ⟨g, by simp [hg, hgD]⟩ (by rw [hUe]; exact hUmin) hD hc hcut
      f1 f2 f3

end Main

/-! ## The public statements -/

/-- A comparison of bundles (`le S T`: `T` is at least as good as `S`) which is total and
transitive, in which no single good is worse than nothing, and in which a good outside both
bundles can be added or removed without changing the comparison.  Ties and worthless goods are
allowed. -/
structure ComparativeOrder (le : Finset M → Finset M → Prop) : Prop where
  total : ∀ S T, le S T ∨ le T S
  trans : ∀ S T R, le S T → le T R → le S R
  empty_le : ∀ g, le ∅ {g}
  cancel : ∀ g S T, g ∉ S → g ∉ T → (le (insert g S) (insert g T) ↔ le S T)

/-- Ties broken by the number of goods give a strict ranking. -/
lemma ComparativeOrder.rank [Fintype M] {le : Finset M → Finset M → Prop}
    (h : ComparativeOrder le) :
    ∃ v : Finset M → ℕ, Canc v ∧ ∀ S T, v S ≤ v T → le S T := by
  classical
  let L : Finset M → Finset M → Prop := fun S T => le S T ∧ (le T S → S.card ≤ T.card)
  have Ltot : ∀ S T, L S T ∨ L T S := fun S T => by
    have := h.total S T; have := Nat.le_total S.card T.card
    simp only [L]; tauto
  have Ltr : ∀ S T R, L S T → L T R → L S R := fun S T R h1 h2 =>
    ⟨h.trans _ _ _ h1.1 h2.1, fun h3 =>
      (h1.2 (h.trans _ _ _ h2.1 h3)).trans (h2.2 (h.trans _ _ _ h3 h1.1))⟩
  let v : Finset M → ℕ := fun S => (univ.filter fun T => L T S).card
  have hv : ∀ S T, v S ≤ v T ↔ L S T := fun S T => by
    constructor
    · intro h1
      by_contra h2
      have h3 := (Ltot S T).resolve_left h2
      have : v T < v S := card_lt_card (by
        rw [ssubset_iff_of_subset]
        · exact ⟨S, by simpa using (Ltot S S).elim id id, by simpa using h2⟩
        · intro R; simpa using fun h4 => Ltr _ _ _ h4 h3)
      omega
    · intro h1
      exact card_le_card (by intro R; simpa using fun h4 => Ltr _ _ _ h4 h1)
  refine ⟨v, ⟨fun g => ?_, fun g S T hS hT => ?_⟩, fun S T h1 => ((hv S T).1 h1).1⟩
  · rw [← not_le, hv]
    intro h1
    have := h1.2 (h.empty_le g)
    simp at this
  · rw [hv, hv]
    simp only [L, h.cancel g S T hS hT, h.cancel g T S hT hS, card_insert_of_notMem hS,
      card_insert_of_notMem hT, Nat.add_le_add_iff_right]

/-- **Theorem A.** Three agents with comparative orders `a`, `b`, `u` on the bundles of a finite
set of goods.  All goods can be divided into `X`, `Y`, `U` so that the owner of `U` finds it at
least as good as `X` and as `Y`, and the owners of `X` and `Y` find their bundles at least as good
as either other bundle after deletion of any one good. -/
theorem comparative [Fintype M] {a b u : Finset M → Finset M → Prop}
    (ha : ComparativeOrder a) (hb : ComparativeOrder b) (hu : ComparativeOrder u) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      u X U ∧ u Y U ∧
      (∀ x ∈ Y, a (Y.erase x) X) ∧ (∀ x ∈ U, a (U.erase x) X) ∧
      (∀ x ∈ X, b (X.erase x) Y) ∧ (∀ x ∈ U, b (U.erase x) Y) := by
  obtain ⟨a', ha', haa⟩ := ha.rank
  obtain ⟨b', hb', hbb⟩ := hb.rank
  obtain ⟨u', hu', huu⟩ := hu.rank
  obtain ⟨X, Y, U, hG, h1, h2⟩ := strict_case ha' hb' hu'
  refine ⟨X, Y, U, disjoint_left.2 fun {g} hg => hG.part.xy g hg,
    disjoint_left.2 fun {g} hg => hG.part.xu g hg,
    disjoint_left.2 fun {g} hg => hG.part.yu g hg, ?_, huu _ _ hG.uX, huu _ _ hG.uY,
    fun x hx => haa _ _ (h1 x hx), fun x hx => haa _ _ (h2 x hx),
    fun x hx => hbb _ _ (hG.bX x hx), fun x hx => hbb _ _ (hG.bU x hx)⟩
  ext g
  have := hG.part.cover g
  simp only [mem_union, mem_univ, iff_true]
  tauto

/-- Theorem A for strict linear orders, in the form of the paper: `lt` is a strict linear order,
every good is better than nothing, and `S < T` iff `S+g < T+g`. -/
theorem strict_linear [Fintype M] {a b u : Finset M → Finset M → Prop}
    (ha : IsStrictTotalOrder _ a) (ha0 : ∀ g, a ∅ {g})
    (hac : ∀ g S T, g ∉ S → g ∉ T → (a S T ↔ a (insert g S) (insert g T)))
    (hb : IsStrictTotalOrder _ b) (hb0 : ∀ g, b ∅ {g})
    (hbc : ∀ g S T, g ∉ S → g ∉ T → (b S T ↔ b (insert g S) (insert g T)))
    (hu : IsStrictTotalOrder _ u) (hu0 : ∀ g, u ∅ {g})
    (huc : ∀ g S T, g ∉ S → g ∉ T → (u S T ↔ u (insert g S) (insert g T))) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      ¬ u U X ∧ ¬ u U Y ∧
      (∀ x ∈ Y, ¬ a X (Y.erase x)) ∧ (∀ x ∈ U, ¬ a X (U.erase x)) ∧
      (∀ x ∈ X, ¬ b Y (X.erase x)) ∧ (∀ x ∈ U, ¬ b Y (U.erase x)) := by
  have key : ∀ {r : Finset M → Finset M → Prop}, IsStrictTotalOrder _ r → (∀ g, r ∅ {g}) →
      (∀ g S T, g ∉ S → g ∉ T → (r S T ↔ r (insert g S) (insert g T))) →
      ComparativeOrder fun S T => ¬ r T S := by
    intro r hr h0 hc
    have tr : ∀ {S T R}, r S T → r T R → r S R := fun h1 h2 => _root_.trans h1 h2
    have ir : ∀ S, ¬ r S S := fun S => irrefl S
    have tri : ∀ S T, r S T ∨ S = T ∨ r T S := fun S T => trichotomous S T
    refine ⟨fun S T => ?_, fun S T R h1 h2 h3 => ?_, fun g h => ir _ (tr h (h0 g)),
      fun g S T hS hT => not_congr (hc g T S hT hS).symm⟩
    · by_contra h; push Not at h; exact ir _ (tr h.1 h.2)
    · rcases tri S T with h | rfl | h
      · exact h2 (tr h3 h)
      · exact h2 h3
      · exact h1 h
  exact comparative (key ha ha0 hac) (key hb hb0 hbc) (key hu hu0 huc)

/-- Theorem A for real-valued valuations that never contradict a comparative order. -/
theorem compatible [Fintype M] {a b u : Finset M → Finset M → Prop}
    (ha : ComparativeOrder a) (hb : ComparativeOrder b) (hu : ComparativeOrder u)
    (va vb vu : Finset M → ℝ) (hva : ∀ S T, a S T → va S ≤ va T)
    (hvb : ∀ S T, b S T → vb S ≤ vb T) (hvu : ∀ S T, u S T → vu S ≤ vu T) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      vu X ≤ vu U ∧ vu Y ≤ vu U ∧
      (∀ x ∈ Y, va (Y.erase x) ≤ va X) ∧ (∀ x ∈ U, va (U.erase x) ≤ va X) ∧
      (∀ x ∈ X, vb (X.erase x) ≤ vb Y) ∧ (∀ x ∈ U, vb (U.erase x) ≤ vb Y) := by
  obtain ⟨X, Y, U, d1, d2, d3, h0, h1, h2, h3, h4, h5, h6⟩ := comparative ha hb hu
  exact ⟨X, Y, U, d1, d2, d3, h0, hvu _ _ h1, hvu _ _ h2, fun x hx => hva _ _ (h3 x hx),
    fun x hx => hva _ _ (h4 x hx), fun x hx => hvb _ _ (h5 x hx), fun x hx => hvb _ _ (h6 x hx)⟩

lemma additive_order {v : M → ℝ} (hv : ∀ g, 0 ≤ v g) :
    ComparativeOrder fun S T : Finset M => ∑ g ∈ S, v g ≤ ∑ g ∈ T, v g :=
  ⟨fun _ _ => le_total _ _, fun _ _ _ => le_trans, fun g => by simpa using hv g,
    fun g S T hS hT => by simp [sum_insert hS, sum_insert hT]⟩

/-- Nondecreasing functions of additive values, for instance additive values with a cap. -/
theorem monotone_of_additive [Fintype M] (a b u : M → ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hu : ∀ g, 0 ≤ u g)
    (fa fb fu : ℝ → ℝ) (hfa : Monotone fa) (hfb : Monotone fb) (hfu : Monotone fu) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      fu (∑ g ∈ X, u g) ≤ fu (∑ g ∈ U, u g) ∧ fu (∑ g ∈ Y, u g) ≤ fu (∑ g ∈ U, u g) ∧
      (∀ x ∈ Y, fa (∑ g ∈ Y.erase x, a g) ≤ fa (∑ g ∈ X, a g)) ∧
      (∀ x ∈ U, fa (∑ g ∈ U.erase x, a g) ≤ fa (∑ g ∈ X, a g)) ∧
      (∀ x ∈ X, fb (∑ g ∈ X.erase x, b g) ≤ fb (∑ g ∈ Y, b g)) ∧
      (∀ x ∈ U, fb (∑ g ∈ U.erase x, b g) ≤ fb (∑ g ∈ Y, b g)) :=
  compatible (additive_order ha) (additive_order hb) (additive_order hu) _ _ _
    (fun _ _ h => hfa h) (fun _ _ h => hfb h) (fun _ _ h => hfu h)

/-- The additive theorem, zeros and ties included. -/
theorem additive [Fintype M] (a b u : M → ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hu : ∀ g, 0 ≤ u g) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      (∑ g ∈ X, u g ≤ ∑ g ∈ U, u g) ∧ (∑ g ∈ Y, u g ≤ ∑ g ∈ U, u g) ∧
      (∀ x ∈ Y, ∑ g ∈ Y.erase x, a g ≤ ∑ g ∈ X, a g) ∧
      (∀ x ∈ U, ∑ g ∈ U.erase x, a g ≤ ∑ g ∈ X, a g) ∧
      (∀ x ∈ X, ∑ g ∈ X.erase x, b g ≤ ∑ g ∈ Y, b g) ∧
      (∀ x ∈ U, ∑ g ∈ U.erase x, b g ≤ ∑ g ∈ Y, b g) :=
  comparative (additive_order ha) (additive_order hb) (additive_order hu)

end EFXOrders
