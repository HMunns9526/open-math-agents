import OMAReductions.R_oeis_a384275_R1_H2_R1

/-! A384275. Separate the finite part from the possible large semiprimes.
The accompanying proof supplies the lag and classification theorem. -/
namespace OMA.R_oeis_a384275_R1_H2_R1_H1_R1
open OMA.S_oeis_a384275

/-- X is the least missing positive even just before the putative fixed point.
The gap bound applies at every prefix, including earlier prefixes needed
for a successor count. In the large range n must be a semiprime. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → ¬ n.Prime → a n = n →
    5000 < n ∧ ¬ 2 ∣ n ∧ ∃ X : ℕ, n < X ∧ 2 ∣ X ∧ X ∉ terms (n-4) ∧
    (∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4)) ∧
    (∀ t w y q : ℕ, 15 ≤ w → ¬ 2 ∣ w → ¬ w.Prime → w ∉ terms t →
      q.Prime → q ∣ w → (∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t) →
      y ≤ w + 2*q*(3*w.sqrt.primeCounting + 40)) ∧
    (∀ p, p.Prime → p ∣ n → X-1 ≤ n + 2*p*(3*n.sqrt.primeCounting + 40)) ∧
    (let K := X.sqrt.primeCounting
     let B := X/3 + 2*K + 2
     let D := X.sqrt + 2*(K+2)
     let A := 1 + Nat.log 5 (X/6 + (K+2))
     X.primeCounting - B.primeCounting ≤
       2*(D.primeCounting+K*A) + 2*K + (B.primeCounting-(X/4).primeCounting) + (X-n)) ∧
    (2^54 ≤ X → X < 4*(Nat.log 2 X+1)*(X-n) ∧
      X < (8*(Nat.log 2 X+1)*n.minFac)^2 ∧
      ∃ q, q.Prime ∧ n.minFac ≤ q ∧ n = n.minFac*q)

/-- Bounded even frontier. The numerical deficit and all-divisor upper
bound are both available for pruning the finite range. -/
def H2 : Prop := ∀ n X : ℕ, 5000 < n → ¬ 2 ∣ n → ¬ n.Prime → n < X → X < 2^54 →
    2 ∣ X → X ∉ terms (n-4) → (∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4)) →
    (∀ p, p.Prime → p ∣ n → X-1 ≤ n + 2*p*(3*n.sqrt.primeCounting + 40)) →
    (let K := X.sqrt.primeCounting
     let B := X/3 + 2*K + 2
     let D := X.sqrt + 2*(K+2)
     let A := 1 + Nat.log 5 (X/6 + (K+2))
     X.primeCounting - B.primeCounting ≤
       2*(D.primeCounting+K*A) + 2*K + (B.primeCounting-(X/4).primeCounting) + (X-n)) →
    a n ≠ n

/-- Large semiprimes, including squares. The earlier-prefix lag estimate
is given here so it does not have to be reproved in the remaining step. -/
def H3 : Prop := ∀ n X p q : ℕ, 5000 < n → ¬ 2 ∣ n → p.Prime → q.Prime → p ≤ q →
    n = p*q → n < X → 2^54 ≤ X → 2 ∣ X → X ∉ terms (n-4) →
    (∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4)) →
    (∀ t w y r : ℕ, 15 ≤ w → ¬ 2 ∣ w → ¬ w.Prime → w ∉ terms t →
      r.Prime → r ∣ w → (∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t) →
      y ≤ w + 2*r*(3*w.sqrt.primeCounting + 40)) →
    X-1 ≤ n + 2*p*(3*n.sqrt.primeCounting + 40) →
    X < 4*(Nat.log 2 X+1)*(X-n) → X < (8*(Nat.log 2 X+1)*p)^2 → a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384275_R1_H2_R1.H1 := by
  intro classify finiteCase largeCase n hn comp _ fixed
  obtain ⟨big,odd,X,nx,ev,miss,used,lag,upper,deficit,tail⟩ := classify n hn comp fixed
  rcases lt_or_ge X (2^54) with low | high
  · exact finiteCase n X big odd comp nx low ev miss used upper deficit fixed
  · obtain ⟨gap,size,q,prime,le,eq⟩ := tail high
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    exact largeCase n X n.minFac q big odd hp prime le eq nx high ev miss used lag
      (upper _ hp (Nat.minFac_dvd n)) gap size fixed

end OMA.R_oeis_a384275_R1_H2_R1_H1_R1
