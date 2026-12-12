import Rainbow.Basic

namespace Rainbow

/-- At each centre, every rainbow triangle meets one of its listed
outer vertices or uses one of its listed colours. -/
structure Blocks {V C : Type*} (c : V → V → C) (S : Finset V) (q : ℕ)
    (X : V → Finset V) (D : V → Finset C) : Prop where
  xv : ∀ v, (X v).card ≤ q
  dc : ∀ v, (D v).card ≤ q
  hit : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S,
    v ≠ u → v ≠ y → u ≠ y →
    c v u ≠ c v y → c v u ≠ c u y → c v y ≠ c u y →
    u ∈ X v ∨ y ∈ X v ∨ c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v

end Rainbow
