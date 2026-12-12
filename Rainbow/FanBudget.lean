import Rainbow.Budget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A distribution at the four-thirds scale

The exact division lemma is copied from the private declaration in
Rainbow.Budget. The cubic inequalities here replace logarithmic estimates.
-/

open Filter Finset

namespace Rainbow

noncomputable def cubeScale (k : ℕ) : ℝ := (k : ℝ) ^ ((4 : ℝ) / 3)

/-- Exact division with a one-unit bonus on a subset of the large labels. -/
private theorem fan_distribute (k n b : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : b ≤ k) :
    ∃ (w : Fin k → ℕ) (B : Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ i ∈ B, w i ≤ b) ∧ (∑ i ∈ B, w i) = (k/2)*b := by
  let p := k/2
  obtain ⟨B, _, hB⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin k))) (n := p) (by simp [p, Nat.div_le_self])
  let E := n.choose 2 - p*b
  let q := k-p
  have hq : 0 < q := by dsimp [p, q]; omega
  have hqk : k ≤ 2*q := by dsimp [p, q]; omega
  have hC : Bᶜ.card = q := by rw [card_compl, Fintype.card_fin, hB]
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
    (s := Bᶜ) (n := E%q) (by rw [hC]; exact (Nat.mod_lt _ hq).le)
  have hE : p*b ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [mul_right_comm]
    exact Nat.mul_le_mul (by dsimp [p]; omega) (by omega)
  have hsmall : b ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ B then b else E/q + if i ∈ S then 1 else 0
  have hsum : (∑ i ∈ B, w i) = p*b := by
    calc
      _ = ∑ _i ∈ B, b := sum_congr rfl fun i hi => by simp [w, hi]
      _ = _ := by simp [hB]
  have hrest : (∑ i ∈ Bᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Bᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => by simp [w, mem_compl.mp hi]
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w, B, ?_, ?_, ?_, hsum⟩
  · rw [← sum_add_sum_compl B, hsum, hrest]
    exact Nat.add_sub_of_le hE
  · intro i
    dsimp [w]
    split_ifs <;> omega
  · intro i hi
    simp [w, hi]

private theorem cubeScale_pow (k : ℕ) : (cubeScale k)^3 = (k : ℝ)^4 := by
  unfold cubeScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (4 : ℝ)/3 * (↑(3 : ℕ) : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem cube_floor (k L : ℕ) (hL : 0 < L) (hk : (2*L)^3 ≤ k) :
    let n := ⌊cubeScale k / L⌋₊
    2*k ≤ n ∧ n^3 * L^3 ≤ k^4 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have h0 : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  let n := ⌊cubeScale k / L⌋₊
  constructor
  · apply Nat.le_floor
    rw [le_div_iff₀ hL']
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) h0
    rw [cubeScale_pow]
    exact_mod_cast show (2*k*L)^3 ≤ k^4 from calc
      _ = (2*L)^3 * k^3 := by ring
      _ ≤ k * k^3 := Nat.mul_le_mul_right _ hk
      _ = k^4 := by ring
  · have hn : (n : ℝ) * L ≤ cubeScale k :=
      (le_div_iff₀ hL').mp (Nat.floor_le (div_nonneg h0 hL'.le))
    have ht := pow_le_pow_left₀ (by positivity) hn 3
    rw [cubeScale_pow, mul_pow] at ht
    exact_mod_cast ht

private theorem cube_cap (k n b P : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hP : 0 < P) (hb : 0 < b) (hbk : b ≤ k) (hkb : k ≤ 2*P*b)
    (hs : n^3 * (4*P)^3 ≤ k^4) :
    let A := n^2/k+1
    A ≤ b^2 ∧ A*n ≤ b^3 ∧ n^2 ≤ b^3 := by
  let A := n^2/k+1
  have hnk : k ≤ n := by omega
  have hnA : n ≤ A := by
    apply Nat.le_succ_of_le
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul_left _ hnk
  have hAk : A*k ≤ 2*n^2 := by
    have h1 := Nat.div_mul_le_self (n^2) k
    have h2 : k ≤ n^2 := by
      rw [sq]
      exact hnk.trans (Nat.le_mul_of_pos_right _ (by omega))
    unfold A
    rw [Nat.add_mul, one_mul]
    omega
  have hAn : A*n ≤ b^3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*(4*P)^3 by positivity)
    calc
      _ = A*k * (n*(4*P)^3) := by ring
      _ ≤ 2*n^2 * (n*(4*P)^3) := Nat.mul_le_mul_right _ hAk
      _ = 2*(n^3 * (4*P)^3) := by ring
      _ ≤ 2*k^4 := Nat.mul_le_mul_left _ hs
      _ = 2*k^3*k := by ring
      _ ≤ 2*(2*P*b)^3*k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkb _))
      _ ≤ b^3 * (k*(4*P)^3) := by
        ring_nf
        omega
  refine ⟨?_, hAn, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hb
    exact (Nat.mul_le_mul_left A (hbk.trans hnk)).trans (hAn.trans_eq (pow_succ _ _))
  · rw [sq]
    exact (Nat.mul_le_mul_right _ hnA).trans hAn

/-- One realizable integer vector defeats any small-colour bound R b²
    under the listed cap and size conditions. -/
theorem fan_budget (R : ℕ) (hp : 1 ≤ R) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊cubeScale k / L⌋₊
      1 ≤ n ∧ ∃ (b A : ℕ) (w : Fin k → ℕ) (B : Finset (Fin k)),
        (∑ i, w i) = n.choose 2 ∧ 1 ≤ b ∧ A ≤ b^2 ∧
        (∀ i, w i ≤ A) ∧ (∀ i ∈ B, w i ≤ b) ∧
        A*n ≤ b^3 ∧ n^2 ≤ b^3 ∧ R*b^2 < ∑ i ∈ B, w i := by
  let P := 4*R
  let L := 4*P
  have hP : 0 < P := by unfold P; omega
  have hL : 0 < L := by unfold L; omega
  refine ⟨L, hL, ?_⟩
  filter_upwards [eventually_ge_atTop P, eventually_ge_atTop ((2*L)^3)] with k hpk hlarge
  let n := ⌊cubeScale k / L⌋₊
  let b := k/P
  have hk : 1 ≤ k := by omega
  obtain ⟨hn, hs⟩ := cube_floor k L hL hlarge
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le hP).mpr (by simpa)
  have hkb : k ≤ 2*P*b := by
    have h1 : k < k/P*P + P := Nat.lt_div_mul_add hP
    have h2 : P ≤ P*(k/P) := Nat.le_mul_of_pos_right _ hb
    rw [mul_comm (k/P) P] at h1
    rw [mul_assoc]
    dsimp [b]; omega
  obtain ⟨hA, hAn, hn2⟩ := cube_cap k n b P hk hn hP hb (Nat.div_le_self _ _) hkb hs
  obtain ⟨w, B, hsum, hw, hB, hcount⟩ :=
    fan_distribute k n b hk hn (Nat.div_le_self _ _)
  refine ⟨show 1 ≤ n by omega, b, _, w, B, hsum, hb, hA, hw, hB, hAn, hn2, ?_⟩
  have hbr : 4 * (R*b) ≤ k := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have hpos : 0 < R*b := Nat.mul_pos hp hb
  rw [hcount, sq, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hb

end Rainbow
