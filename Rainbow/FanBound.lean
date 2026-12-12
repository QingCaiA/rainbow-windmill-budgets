import Rainbow.FanStep

/-! A reciprocal potential sums the inverse-square costs with integer
arithmetic. The potential is used only above the cutoff. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A q m : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u : V} {r : C}

namespace Petals

noncomputable def allowance (q m : ℕ) := 2*q*m^2 + rate q m

private lemma tail (H : Caps c S B b A) (G : Lists c S q D)
    (hq : 12 ≤ q) (ht : T ⊆ S) (sm : T.card ≤ m^2*b) :
    ∑ v ∈ T, (targets c S B D v).card ≤ 2*q*m^2*b^2 := by
  calc
    _ ≤ ∑ _v ∈ T, 2*q*b := by
      apply sum_le_sum
      intro v hv
      exact (card_filter_le _ _).trans (listed_row H G hq (ht hv))
    _ = T.card*(2*q*b) := by simp
    _ ≤ m^2*b*(2*q*b) := Nat.mul_le_mul_right _ sm
    _ = _ := by ring

private lemma reciprocal {x y z p J K : ℕ}
    (yp : 0 < y) (xy : y+1 = x) (prev : y*p + J ≤ y*K) (cost : x^2*z ≤ J) :
    x*(z+p) + J ≤ x*K := by
  subst x
  apply Nat.le_of_mul_le_mul_left _ yp
  linarith only [Nat.mul_le_mul_left (y+1) prev,cost,Nat.zero_le (y*z),Nat.zero_le z]

lemma potential (H : Caps c S B b A) (G : Lists c S q D)
    (hq : 12 ≤ q) (hm : 100*q ≤ m) (wide : 16*q*(q+4) ≤ m)
    (cap : A*S.card ≤ b^3) (ht : T ⊆ S) (big : m^2*b ≤ T.card) :
    T.card*(∑ v ∈ T, (targets c S B D v).card) + rate q m*b^3 ≤
      T.card*(allowance q m*b^2) := by
  have p := H.pos
  have cut : b ≤ m^2*b := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases big.eq_or_lt with e|e
    · have a := tail H G hq ht e.ge
      unfold allowance
      linarith only [Nat.mul_le_mul_left T.card a,
        Nat.mul_le_mul_right (rate q m*b^2) (cut.trans e.le)]
    obtain ⟨v,hv,z⟩ := step H G ht hq hm wide cap e
    have eq := card_erase_add_one hv
    rw [← add_sum_erase _ _ hv]
    exact reciprocal (by omega : 0 < (T.erase v).card) eq
      (ih (T.erase v) (erase_ssubset hv) ((erase_subset _ _).trans ht) (by omega)) z

theorem rows (H : Caps c S B b A) (G : Lists c S q D)
    (hq : 12 ≤ q) (hm : 100*q ≤ m) (wide : 16*q*(q+4) ≤ m)
    (cap : A*S.card ≤ b^3) :
    ∑ v ∈ S, (targets c S B D v).card ≤ allowance q m*b^2 := by
  rcases le_total S.card (m^2*b) with e|e
  · exact (tail H G hq Subset.rfl e).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have p := H.pos
  have z := potential H G hq hm wide cap Subset.rfl e
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans z)
    (lt_of_lt_of_le (Nat.mul_pos (pow_pos (by omega : 0 < m) _) p) e)

end Petals

open Petals

noncomputable def fanConst (t : ℕ) : ℕ :=
  let q := 5*t+12
  let m := 100*q*(q+4)
  4*q + 2*allowance q m + 1

theorem fan_bound {t : ℕ} (H : Caps c S B b A) (bad : ¬ Fan c S t)
    (cap : A*S.card ≤ b^3) (ns : S.card^2 ≤ b^3) :
    mass c S B ≤ fanConst t*b^2 := by
  obtain ⟨D,G⟩ := fan_lists bad
  let q := 5*t+12
  let m := 100*q*(q+4)
  have z := rows H G (by omega) (m := m) (by change 100*q ≤ m; unfold m; nlinarith)
    (by change 16*q*(q+4) ≤ m; unfold m; nlinarith) cap
  apply (targets_cover H D).trans
  change _ ≤ (4*q + 2*allowance q m + 1)*b^2
  change (∑ v ∈ S, (targets c S B D v).card) ≤ allowance q m*b^2 at z
  have d : doubleMass c S B D ≤ 4*q*b^2 := double_bound H G.size ns
  linarith only [z,d,Nat.zero_le (b^2)]

end Rainbow
