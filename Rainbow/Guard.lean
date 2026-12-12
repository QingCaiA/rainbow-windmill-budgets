import Rainbow.Windmill

/-!
# A colour-only transversal for butterflies

Sharing an outer vertex already forces a shared spoke colour.
The initial triangle contributes three colours. For each of them
that is avoidable, add all colours of a triangle avoiding it.
-/

namespace Rainbow
open Finset

variable {V C : Type*} {c : V → V → C} {S : Finset V} {v : V}

/-- E lists the colours common to every rainbow triangle at a centre.
D also includes witnesses to avoid each non-common spoke colour. -/
structure Guard (c : V → V → C) (S : Finset V) (D E : V → Finset C) : Prop where
  size : ∀ v, (D v).card ≤ 12
  sub : ∀ v, E v ⊆ D v
  cover : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v
  avoid : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) → c v u ∉ E v →
    c v y ∈ D v ∨ c u y ∈ D v
  common : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    ∀ d ∈ E v, d = c v u ∨ d = c v y ∨ d = c u y

private noncomputable def ink (c : V → V → C) (v : V) (p : V × V) : Finset C := by
  classical
  exact {c v p.1, c v p.2, c p.1 p.2}

private theorem ink_three {p : V × V} (h : Blade c S v p) :
    (ink c v p).card = 3 := by
  classical
  simp [ink,h.spokes,h.first,h.second]

private theorem ink_hit {p r : V × V} (bad : ¬ FanAt c S v 2)
    (hp : Blade c S v p) (hr : Blade c S v r) :
    ∃ d ∈ ink c v p, d ∈ ink c v r := by
  classical
  obtain ⟨z,a,b⟩ := butterfly_iff.mp bad p hp r hr
  cases z with
  | inl x =>
    simp [marks] at a b
    refine ⟨c v x,?_,?_⟩
    · rcases a with rfl | rfl <;> simp [ink]
    · rcases b with rfl | rfl <;> simp [ink]
  | inr d => exact ⟨d,by simpa [marks,ink] using a,by simpa [marks,ink] using b⟩

private theorem guard_at (bad : ¬ Fan c S 2) (v : V) :
    ∃ D E : Finset C, D.card ≤ 12 ∧ E ⊆ D ∧
      ∀ _ : v ∈ S, ∀ p, Blade c S v p →
        (∃ d ∈ ink c v p, d ∈ D) ∧
        (∀ i ∉ E, ∃ d ∈ ink c v p, d ∈ D ∧ d ≠ i) ∧
        E ⊆ ink c v p := by
  classical
  by_cases ex : v ∈ S ∧ ∃ a, Blade c S v a
  · obtain ⟨hv,a,ha⟩ := ex
    have nope : ¬ FanAt c S v 2 := fun h => bad ⟨v,hv,h⟩
    let A := ink c v a
    let E := A.filter fun d => ∀ p, Blade c S v p → d ∈ ink c v p
    have choices (i : C) : ∃ p, Blade c S v p ∧ (i ∉ E → i ∉ ink c v p) := by
      by_cases hi : i ∈ E
      · exact ⟨a,ha,fun hn => (hn hi).elim⟩
      by_cases h : i ∈ A
      · have e : ¬ ∀ p, Blade c S v p → i ∈ ink c v p :=
          fun hit => hi (mem_filter.mpr ⟨h,hit⟩)
        push_neg at e
        obtain ⟨p,hp,no⟩ := e
        exact ⟨p,hp,fun _ => no⟩
      exact ⟨a,ha,fun _ => h⟩
    choose f hf using choices
    let R := fun i => ink c v (f i)
    let D := A ∪ A.biUnion R
    have ad : A ⊆ D := subset_union_left
    refine ⟨D,E,?_,(filter_subset _ _).trans ad,?_⟩
    · have ax : A.card = 3 := ink_three ha
      have h := card_biUnion_le_card_mul A R 3
        (fun i _ => (ink_three (hf i).1).le)
      apply (card_union_le _ _).trans
      omega
    intro _ p hp
    obtain ⟨j,hj,ja⟩ := ink_hit nope hp ha
    refine ⟨⟨j,hj,ad ja⟩,?_,fun i hi => (mem_filter.mp hi).2 p hp⟩
    intro i ni
    by_cases hi : i ∈ A
    · obtain ⟨d,hd,df⟩ := ink_hit nope hp (hf i).1
      refine ⟨d,hd,mem_union_right _ (mem_biUnion.mpr ⟨i,hi,df⟩),?_⟩
      exact fun eq => (hf i).2 ni (eq ▸ df)
    exact ⟨j,hj,ad ja,fun eq => hi (eq ▸ ja)⟩
  exact ⟨∅,∅,by simp,Subset.rfl,fun hv p hp => (ex ⟨hv,p,hp⟩).elim⟩

theorem guards (sym : ∀ x y, c x y = c y x) (bad : ¬ Fan c S 2) :
    ∃ D E, Guard c S D E := by
  classical
  choose D E h using guard_at bad
  refine ⟨D,E,fun v => (h v).1,fun v => (h v).2.1,?_,?_,?_⟩
  · intro v hv u _ y _ b
    obtain ⟨d,hd,hD⟩ := ((h v).2.2 hv (u,y) b).1
    simp [ink] at hd
    rcases hd with rfl | rfl | rfl <;> simp [hD]
  · intro v hv u _ y _ b ni
    have reverse : Blade c S v (y,u) :=
      ⟨b.right,b.left,b.vr,b.vl,b.lr.symm,b.spokes.symm,
        by simpa only [sym y u] using b.second,by simpa only [sym y u] using b.first⟩
    obtain ⟨d,hd,hD,ne⟩ := ((h v).2.2 hv (y,u) reverse).2.1 _ ni
    simp [ink,sym y u,ne] at hd
    rcases hd with rfl | rfl <;> simp [hD]
  · intro v hv u _ y _ b i hi
    simpa [ink] using ((h v).2.2 hv (u,y) b).2.2 hi

end Rainbow
