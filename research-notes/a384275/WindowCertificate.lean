import OMAReductions.R_oeis_a384275_R1

/-! Integer rectangle counts and their meaning for real interval parameters. -/
namespace ShannonWindows

private def smooth (q n : ℕ) := 0 < n ∧ n.primeFactorsList.all (· < q) = true
private def rough (q n : ℕ) := 0 < n ∧ n.primeFactorsList.all (q ≤ ·) = true
private instance (q n : ℕ) : Decidable (smooth q n) := inferInstanceAs (Decidable (_ ∧ _))
private instance (q n : ℕ) : Decidable (rough q n) := inferInstanceAs (Decidable (_ ∧ _))

private def guaranteed (q a b c : ℕ) := (Finset.range a).filter
  (fun k => b < k+c ∧ smooth q k)
private def possible (q a b c d : ℕ) := (Finset.range (2*b+1)).filter
  (fun p => 12*a ≤ 6*p+35*d ∧ 3*p+10*c ≤ 6*b ∧ rough q p)

/-- The injection required by the deficit argument, on positive integers. -/
def HasInjection (x H Q : ℝ) : Prop :=
  let source := {k : ℕ | 0 < k ∧ x-H < k ∧ (k:ℝ) < x ∧
    ∀ p ∈ k.primeFactorsList, (p:ℝ) < Q}
  ∃ f : ℕ → ℕ, Set.InjOn f source ∧ ∀ k ∈ source, 0 < f k ∧
    2*x-35*H/6 < (f k : ℝ) ∧ (f k : ℝ) ≤ 2*x-10*H/3 ∧
    ∀ p ∈ (f k).primeFactorsList, Q < (p:ℝ)

theorem rectangle_sound {q a b c d : ℕ} {x H Q : ℝ}
    (left : (a:ℝ) ≤ x) (right : x ≤ b) (bottom : (c:ℝ) ≤ H) (top : H ≤ d)
    (threshold : (q:ℝ) ≤ Q)
    (surplus : (possible q a b c d).card < (guaranteed q a b c).card) :
    ¬ HasInjection x H Q := by
  rintro ⟨f,inj,eligible⟩
  let A := guaranteed q a b c
  let B := possible q a b c d
  have inside (k : ℕ) (hk : k ∈ A) : 0 < k ∧ x-H < k ∧ (k:ℝ) < x ∧
      ∀ p ∈ k.primeFactorsList, (p:ℝ) < Q := by
    obtain ⟨hr,lo,hpos,factors⟩ := Finset.mem_filter.mp hk
    have lo' : (b:ℝ) < (k:ℝ)+c := by exact_mod_cast lo
    have hr' : (k:ℝ) < a := by exact_mod_cast Finset.mem_range.mp hr
    refine ⟨hpos,by linarith,by linarith,?_⟩
    intro p hp
    have small : p < q := of_decide_eq_true (List.all_eq_true.mp factors _ hp)
    exact lt_of_lt_of_le (by exact_mod_cast small) threshold
  have maps : Set.MapsTo f A B := by
    intro k hk
    obtain ⟨pos,low,high,factors⟩ := eligible k (inside k hk)
    have hn : (0:ℝ) ≤ c := Nat.cast_nonneg _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),?_,?_,pos,?_⟩
    · have : (f k:ℝ) ≤ 2*(b:ℝ) := by linarith
      exact_mod_cast this
    · have : 12*(a:ℝ) ≤ 6*(f k:ℝ)+35*(d:ℝ) := by linarith
      exact_mod_cast this
    · have : 3*(f k:ℝ)+10*(c:ℝ) ≤ 6*(b:ℝ) := by linarith
      exact_mod_cast this
    · apply List.all_eq_true.mpr
      intro p hp
      apply decide_eq_true
      have : (q:ℝ) ≤ p := threshold.trans (factors _ hp).le
      exact_mod_cast this
  exact surplus.not_ge (Finset.card_le_card_of_injOn f maps
    (fun i hi j hj e => inj (inside i hi) (inside j hj) e))

/-- Refine a failed comparison along the longer side as in the project
checker. A unit box or an exhausted recursion budget must pass on its own. -/
def certify (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | fuel, a, b, c, d =>
    if (possible q a b c d).card < (guaranteed q a b c).card then true
    else match fuel with
      | 0 => false
      | k+1 =>
        if 1 < b-a ∧ d-c ≤ b-a then
          let mid := (a+b)/2
          certify q k a mid c d && certify q k mid b c d
        else if 1 < d-c then
          let mid := (c+d)/2
          certify q k a b c mid && certify q k a b mid d
        else false

/-- A successful finite Boolean calculation rules out all real parameter
pairs in the closed rectangle, including pairs on subdivision boundaries. -/
theorem certify_sound {q fuel : ℕ} {x H Q : ℝ} (threshold : (q:ℝ) ≤ Q) :
    ∀ a b c d : ℕ, (a:ℝ) ≤ x → x ≤ b → (c:ℝ) ≤ H → H ≤ d →
      certify q fuel a b c d = true → ¬ HasInjection x H Q := by
  induction fuel with
  | zero =>
    intro a b c d ha hb hc hd ok
    by_cases h : (possible q a b c d).card < (guaranteed q a b c).card
    · exact rectangle_sound ha hb hc hd threshold h
    · simp [certify,h] at ok
  | succ k ih =>
    intro a b c d ha hb hc hd ok
    by_cases h : (possible q a b c d).card < (guaranteed q a b c).card
    · exact rectangle_sound ha hb hc hd threshold h
    · by_cases horizontal : 1 < b-a ∧ d-c ≤ b-a
      · simp only [certify,if_neg h,if_pos horizontal,Bool.and_eq_true] at ok
        by_cases first : x ≤ (((a+b)/2 : ℕ):ℝ)
        · exact ih _ _ _ _ ha first hc hd ok.1
        · exact ih _ _ _ _ (le_of_not_ge first) hb hc hd ok.2
      · by_cases vertical : 1 < d-c
        · simp only [certify,if_neg h,if_neg horizontal,if_pos vertical,Bool.and_eq_true] at ok
          by_cases first : H ≤ (((c+d)/2 : ℕ):ℝ)
          · exact ih _ _ _ _ ha hb hc first ok.1
          · exact ih _ _ _ _ ha hb (le_of_not_ge first) hd ok.2
        · simp only [certify,if_neg h,if_neg horizontal,if_neg vertical,Bool.false_eq_true] at ok

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem four_rectangles : ∀ i : Fin 4,
    (possible 471 (900+28*i.val) (928+28*i.val) 210 608).card <
    (guaranteed 471 (900+28*i.val) (928+28*i.val) 210).card := by decide +kernel

/-- The first full x-band of the C++ certificate, with its entire real H range. -/
theorem first_band {x H Q : ℝ} (lo : 900 ≤ x) (hi : x ≤ 1012)
    (bot : 210 ≤ H) (ht : H ≤ 3*x/5) (hq : 471 ≤ Q) : ¬ HasInjection x H Q := by
  have close (i : Fin 4) (ha : (900+28*(i.val:ℝ)) ≤ x) (hb : x ≤ 928+28*(i.val:ℝ)) :=
    rectangle_sound (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast bot)
      (by push_cast; linarith : H ≤ ((608:ℕ):ℝ)) (by exact_mod_cast hq) (four_rectangles i)
  by_cases h1 : x ≤ 928
  · exact close 0 (by norm_num; linarith) (by norm_num; linarith)
  by_cases h2 : x ≤ 956
  · exact close 1 (by norm_num; linarith) (by norm_num; linarith)
  by_cases h3 : x ≤ 984
  · exact close 2 (by norm_num; linarith) (by norm_num; linarith)
  exact close 3 (by norm_num; linarith) (by norm_num; linarith)

end ShannonWindows
