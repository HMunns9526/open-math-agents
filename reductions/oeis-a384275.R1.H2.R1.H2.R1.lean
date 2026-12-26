import OMAReductions.R_oeis_a384275_R1_H2_R1

-- Reduction oeis-a384275.R1.H2.R1.H2.R1 of the fresh-prime step of A384275.
-- Credit: @HMunns9526. The companion proof establishes H1.
namespace OMA.R_oeis_a384275_R1_H2_R1_H2_R1
open OMA.S_oeis_a384275

/-- A fresh prime at a fixed index forces a double beyond the certified
prefix, with enough earlier high odd terms to cover the prime deficit. -/
def H1 : Prop := ∀ p X : ℕ, p.Prime → 128 < X → p ∣ X →
    (∀ x ∈ terms (X-4), ¬ p ∣ x) → a X = X →
    X = 2*p ∧ 2400 < X ∧
    X.primeCounting - (X/3 + 2*X.sqrt.primeCounting + 2).primeCounting ≤
    ((Finset.range (X-3)).filter (fun k =>
      X < (terms k).headD 0 ∧ ¬ 2 ∣ (terms k).headD 0)).card +
      X.sqrt.primeCounting + ((X/3 + 2*X.sqrt.primeCounting + 2).primeCounting -
        (X/4).primeCounting)

/-- Remaining counting estimate. This involves only the prefix before X.
All smaller positive evens have appeared, its head is even, and no
multiple of p has appeared. No fixed-point assumption is needed. -/
def H2 : Prop := ∀ p X : ℕ, p.Prime → X = 2*p → 2400 < X →
    (∀ x ∈ terms (X-4), ¬ p ∣ x) → 2 ∣ (terms (X-4)).headD 0 →
    (∀ m, 0 < m → m < p → m*2 ∈ terms (X-4)) →
    ((Finset.range (X-3)).filter (fun k =>
      X < (terms k).headD 0 ∧ ¬ 2 ∣ (terms k).headD 0)).card +
      X.sqrt.primeCounting + ((X/3 + 2*X.sqrt.primeCounting + 2).primeCounting -
        (X/4).primeCounting) <
    X.primeCounting - (X/3 + 2*X.sqrt.primeCounting + 2).primeCounting

theorem main : H1 → H2 → OMA.R_oeis_a384275_R1_H2_R1.H2 := by
  intro necessary upper p q hp _ _ big fresh head _ smaller fixed
  obtain ⟨eq,large,lower⟩ := necessary p (p*q) hp big (dvd_mul_right p q) fresh fixed
  have two : q = 2 := Nat.eq_of_mul_eq_mul_left hp.pos (eq.trans (Nat.mul_comm 2 p))
  subst q
  exact (Nat.not_lt_of_ge lower) (upper p (p*2) hp eq large fresh head smaller)

end OMA.R_oeis_a384275_R1_H2_R1_H2_R1
