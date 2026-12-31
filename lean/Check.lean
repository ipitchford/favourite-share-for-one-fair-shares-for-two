import Boundary
/-! Theorem A and the additive corollary restated with Mathlib notions only, then all axioms. -/
theorem check_orders {M : Type} [Fintype M] [DecidableEq M] (a b u : Finset M → Finset M → Prop)
    (h : ∀ le ∈ ({a, b, u} : Set (Finset M → Finset M → Prop)),
      (∀ S T, le S T ∨ le T S) ∧ (∀ S T R, le S T → le T R → le S R) ∧ (∀ g, le ∅ {g}) ∧
      ∀ g S T, g ∉ S → g ∉ T → (le (insert g S) (insert g T) ↔ le S T)) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      u X U ∧ u Y U ∧
      (∀ x ∈ Y, a (Y.erase x) X) ∧ (∀ x ∈ U, a (U.erase x) X) ∧
      (∀ x ∈ X, b (X.erase x) Y) ∧ (∀ x ∈ U, b (U.erase x) Y) :=
  EFXOrders.comparative
    (let ⟨h1, h2, h3, h4⟩ := h a (by simp); ⟨h1, h2, h3, h4⟩)
    (let ⟨h1, h2, h3, h4⟩ := h b (by simp); ⟨h1, h2, h3, h4⟩)
    (let ⟨h1, h2, h3, h4⟩ := h u (by simp); ⟨h1, h2, h3, h4⟩)

theorem check_additive {M : Type} [Fintype M] [DecidableEq M] (a b u : M → ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hu : ∀ g, 0 ≤ u g) :
    ∃ X Y U : Finset M,
      Disjoint X Y ∧ Disjoint X U ∧ Disjoint Y U ∧ X ∪ Y ∪ U = Finset.univ ∧
      (∑ g ∈ X, u g ≤ ∑ g ∈ U, u g) ∧ (∑ g ∈ Y, u g ≤ ∑ g ∈ U, u g) ∧
      (∀ x ∈ Y, ∑ g ∈ Y.erase x, a g ≤ ∑ g ∈ X, a g) ∧
      (∀ x ∈ U, ∑ g ∈ U.erase x, a g ≤ ∑ g ∈ X, a g) ∧
      (∀ x ∈ X, ∑ g ∈ X.erase x, b g ≤ ∑ g ∈ Y, b g) ∧
      (∀ x ∈ U, ∑ g ∈ U.erase x, b g ≤ ∑ g ∈ Y, b g) :=
  EFXOrders.additive a b u ha hb hu

#print axioms check_orders
#print axioms check_additive
#print axioms EFXOrders.strict_linear
#print axioms EFXOrders.compatible
#print axioms EFXOrders.monotone_of_additive
open EFXBoundary
#print axioms order5_comparative
#print axioms order5_strict
#print axioms order5_not_additive
#print axioms a7sub_ok
#print axioms b7sub_ok
#print axioms seven_goods_sub
#print axioms seven_goods_sub_control
#print axioms a7sup_ok
#print axioms b7sup_ok
#print axioms seven_goods_sup
#print axioms seven_goods_sup_control
#print axioms u6sub_ok
#print axioms six_goods_sub
#print axioms six_goods_sub_control
#print axioms u6sup_ok
#print axioms six_goods_sup
#print axioms six_goods_sup_control
#print axioms four_goods_priority
#print axioms four_goods_control
#print axioms eight_chores
#print axioms eight_chores_control
