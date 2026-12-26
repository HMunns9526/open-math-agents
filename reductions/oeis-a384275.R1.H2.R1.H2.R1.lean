import OMAReductions.R_oeis_a384275_R1_H2_R1

-- Reduction oeis-a384275.R1.H2.R1.H2.R1 of the fresh-prime step of A384275.
-- Credit: @HMunns9526. The accompanying proof establishes H1.
namespace OMA.R_oeis_a384275_R1_H2_R1_H2_R1
open OMA.S_oeis_a384275

/-- Every hypothetical fixed index with a new prime factor is twice
that prime, exceeds the certified range and violates a prime count. -/
def H1 : Prop := ∀ p X : ℕ, p.Prime → 128 < X → p ∣ X →
    (∀ x ∈ terms (X-4), ¬ p ∣ x) → a X = X →
    X = 2*p ∧ 16384 < X ∧ ¬ (
    let K := X.sqrt.primeCounting
    let B := X/3 + 2*K + 2
    let D := X.sqrt + 2*(K+2)
    let A := 1 + Nat.log 5 (X/6 + (K+2))
    2*(D.primeCounting + K*A) + 2*K +
      (B.primeCounting - (X/4).primeCounting) < X.primeCounting - B.primeCounting)

/-- The only remaining estimate is independent of the greedy sequence.
It follows on paper from Rosser and Schoenfeld (1962), Theorem 2. -/
def H2 : Prop := ∀ X : ℕ, 16384 < X →
    let K := X.sqrt.primeCounting
    let B := X/3 + 2*K + 2
    let D := X.sqrt + 2*(K+2)
    let A := 1 + Nat.log 5 (X/6 + (K+2))
    2*(D.primeCounting + K*A) + 2*K +
      (B.primeCounting - (X/4).primeCounting) < X.primeCounting - B.primeCounting

theorem main : H1 → H2 → OMA.R_oeis_a384275_R1_H2_R1.H2 := by
  intro necessary estimate p q hp _ _ big fresh _ _ _ fixed
  obtain ⟨_,large,bad⟩ := necessary p (p*q) hp big (dvd_mul_right p q) fresh fixed
  exact bad (estimate _ large)

end OMA.R_oeis_a384275_R1_H2_R1_H2_R1
