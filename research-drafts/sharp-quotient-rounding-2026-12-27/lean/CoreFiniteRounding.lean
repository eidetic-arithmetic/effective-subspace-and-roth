import Init

namespace CoreFiniteRounding

/-- A binary rounding step chooses one of two successor states. -/
abbrev Split (State : Type) := State → State × State

/-- All states reachable after applying every split in order. -/
def leaves {State : Type} : List (Split State) → State → List State
  | [], x => [x]
  | split :: rest, x =>
      let children := split x
      leaves rest children.1 ++ leaves rest children.2

/-- If a predicate at a state guarantees it at one of the two successors,
then it reaches at least one leaf of every finite sequence of splits. -/
theorem exists_leaf_satisfying
    {State : Type} (steps : List (Split State)) (good : State → Prop)
    (step_selects : ∀ (split : Split State) (x : State), good x →
      good (split x).1 ∨ good (split x).2) :
    ∀ x, good x → ∃ y, y ∈ leaves steps x ∧ good y := by
  induction steps with
  | nil =>
      intro x hx
      exact ⟨x, by simp [leaves], hx⟩
  | cons step rest ih =>
      intro x hx
      obtain hleft | hright := step_selects step x hx
      · obtain ⟨y, hy, hgood⟩ := ih (step x).1 hleft
        exact ⟨y, by simp [leaves, hy], hgood⟩
      · obtain ⟨y, hy, hgood⟩ := ih (step x).2 hright
        exact ⟨y, by simp [leaves, hy], hgood⟩

end CoreFiniteRounding
