import OMAReductions.R_oeis_a384275_R1_H2_R1_H2_R1

-- Credit: @HMunns9526. Based on our PrimeIntroductions research note
-- (revision 93bc9dcb0855be098a7477adef36f88c0b771657).

/-! First appearances of prime factors in Scott R. Shannon's sequence A384275.
The finite-prefix and greedy specification lemmas are from @vidvudsc's
merged proof of oeis-a384275.R1.H1 (PR 229270, building on the permutation
result of @fundedkaizen in PR 163840).
Credit: @ZedingZhang for the first-multiple counting argument. -/
namespace ShannonCrossings
open OMA.S_oeis_a384275

private lemma gcd_gt_one {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private lemma shared_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

noncomputable def value (k : ℕ) : ℕ := (terms k).headD 0

private lemma value_zero : value 0 = 4 := rfl

private lemma value_succ (k : ℕ) : value (k + 1) = next (terms k) := rfl

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hB x hx).trans (le_max_right _ _)

private lemma two_old (k : ℕ) : 2 ∈ (terms k).tail := by
  induction k with
  | zero => decide
  | succ k ih =>
      change 2 ∈ terms k
      exact List.mem_of_mem_tail ih

private def Old (k m : ℕ) : Prop := ∃ x ∈ (terms k).tail, 1 < m.gcd x

private lemma even_old {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) (k : ℕ) : Old k m :=
  ⟨2, two_old k, gcd_gt_one (by decide : 1 < 2) he dvd_rfl hm⟩

private lemma step_spec (k : ℕ) (hk : 1 < value k) :
    0 < value (k + 1) ∧ value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ Old k (value (k + 1)) := by
  obtain ⟨B,hB⟩ := bounded_list (terms k)
  let m := 2 * value k * (B+1)
  have hl : B+1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  have hv : value k ∣ m := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < x.gcd (value k) ∧ Old k x})
  exact ⟨m, by omega, fun hf => (by have := hB _ hf; omega),
    gcd_gt_one hk hv dvd_rfl (by omega), even_old (by omega) h2 k⟩

private lemma value_gt_one (k : ℕ) : 1 < value k := by
  induction k with
  | zero => rw [value_zero]; decide
  | succ k ih =>
      obtain ⟨hpos, _, hg, _⟩ := step_spec k ih
      exact hg.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))

private lemma step (k : ℕ) :
    value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ Old k (value (k + 1)) :=
  (step_spec k (value_gt_one k)).2

private lemma greedy {k m : ℕ} (hp : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k)) (hb : Old k m) : value (k + 1) ≤ m := by
  rw [value_succ, next]
  exact Nat.sInf_le ⟨hp, hf, hg, hb⟩

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ (x = 1 ∨ x = 2) ∨ ∃ i ≤ k, x = value i := by
  induction k with
  | zero => simp [terms, value_zero]; tauto
  | succ k ih =>
      change x ∈ value (k + 1) :: terms k ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨i, hi, h⟩)
        · exact Or.inr ⟨k + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · obtain hlt | heq := lt_or_eq_of_le hi
          · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
          · exact Or.inl (heq ▸ h)

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl
private lemma a_two : a 2 = 2 := rfl

private lemma a_add_three (k : ℕ) : a (k + 3) = value k := by
  unfold a
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  have h : k + 3 + 3 - 1 - (k + 3 - 1) = 3 := by omega
  rw [h]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ n = 2 ∨ ∃ k, n = k+3 := by
  by_cases h : n = 1
  · exact Or.inl h
  by_cases h' : n = 2
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨n-3, by omega⟩)

/-- If a prime first appears in `p*c`, the cofactor still shares an old prime
with each of the two witnesses used by the greedy definition. -/
private theorem strip_new_prime {p c x : ℕ} (hp : p.Prime) (fresh : ¬ p ∣ x)
    (shared : 1 < (p*c).gcd x) : ∃ q, q.Prime ∧ q ∣ c ∧ q ∣ x := by
  obtain ⟨q, hq, hm, hx⟩ := shared_prime shared
  rcases hq.dvd_mul.mp hm with h | h
  · have e : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 h
    exact False.elim (fresh (e ▸ hx))
  · exact ⟨q, hq, h, hx⟩

private theorem first_multiple_data (k p c : ℕ) (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) (he : value (k+1) = p*c) :
    1 < c ∧ (∀ m, 0 < m → m < p → m*c ∈ terms k) ∧
    ∃ s, s.Prime ∧ s ∣ c ∧ s ∣ value k ∧ ∃ z ∈ (terms k).tail, s ∣ z := by
  classical
  obtain ⟨_, ha, x, hx, hb⟩ := step k
  rw [he] at ha hb
  have hhead : value k ∈ terms k := mem_terms.2 (Or.inr ⟨k, le_rfl, rfl⟩)
  obtain ⟨q, hq, hqc, hqv⟩ := strip_new_prime hp (fresh _ hhead) ha
  obtain ⟨r, hr, hrc, hrx⟩ := strip_new_prime hp (fresh _ (List.mem_of_mem_tail hx)) hb
  have hc0 : 0 < c := by
    have h := value_gt_one (k+1)
    rw [he] at h
    by_contra hh
    have : c = 0 := by omega
    simp [this] at h
  have hc : 1 < c := hq.one_lt.trans_le (Nat.le_of_dvd hc0 hqc)
  have oldmul (m : ℕ) (hm : 0 < m) (hmp : m < p) : m*c ∈ terms k := by
    by_contra hn
    have hmc := Nat.mul_pos hm hc0
    have ha' := gcd_gt_one hq.one_lt (dvd_mul_of_dvd_right hqc m) hqv hmc
    have hb' : Old k (m*c) := ⟨x, hx, gcd_gt_one hr.one_lt (dvd_mul_of_dvd_right hrc m) hrx hmc⟩
    have hle := greedy hmc hn ha' hb'
    rw [he] at hle
    exact (not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_right hmp hc0)
  have hc_mem : c ∈ terms k := by simpa using oldmul 1 (by decide) hp.one_lt
  have locate (l : List ℕ) (h : c ∈ l) : c = l.headD 0 ∨ c ∈ l.tail := by
    cases l with
    | nil => simp at h
    | cons a l => exact List.mem_cons.mp h
  refine ⟨hc, oldmul, ?_⟩
  rcases locate (terms k) hc_mem with head | tail
  · have hrv : r ∣ value k := by change r ∣ (terms k).headD 0; rwa [← head]
    exact ⟨r,hr,hrc,hrv,x,hx,hrx⟩
  · exact ⟨q,hq,hqc,hqv,c,tail,hqc⟩

private theorem first_multiple_bound (k p c : ℕ) (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) (he : value (k+1) = p*c) : p ≤ k+3 := by
  classical
  obtain ⟨hc,oldmul,_⟩ := first_multiple_data k p c hp fresh he
  have hc0 : 0 < c := by omega
  let f (m : ℕ) := if m = 0 then 1 else m*c
  have hm : Set.MapsTo f (↑(Finset.range p)) (↑(terms k).toFinset) := by
    intro m hm
    have hmp := Finset.mem_range.mp hm
    apply List.mem_toFinset.mpr
    by_cases h : m = 0
    · simpa [f,h] using ((mem_terms (k := k)).2 (Or.inl (Or.inl rfl)) : 1 ∈ terms k)
    · simpa [f,h] using oldmul m (by omega) hmp
  have hi : Set.InjOn f (↑(Finset.range p)) := by
    intro b _ d _ heq
    by_cases hb0 : b=0 <;> by_cases hd0 : d=0
    · omega
    · have hd := Nat.le_mul_of_pos_left c (by omega : 0 < d)
      simp [f,hb0,hd0] at heq
      omega
    · have hb := Nat.le_mul_of_pos_left c (by omega : 0 < b)
      simp [f,hb0,hd0] at heq
      omega
    · simpa [f,hb0,hd0,mul_right_cancel_iff_of_pos hc0] using heq
  have count := (Finset.card_le_card_of_injOn f hm hi).trans (List.toFinset_card_le (l := terms k))
  simpa [terms_length] using count

private theorem prime_factor_in_prefix {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (k : ℕ) :
    ∀ x ∈ terms k, p ∣ x → p < k+3 := by
  induction k with
  | zero =>
    intro x hx hd
    change x ∈ [4,2,1] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h4 : p ∣ 2*2 := hd
      have h2 : p ∣ 2 := (hp.dvd_mul.mp h4).elim id id
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
  | succ k ih =>
    intro x hx hd
    change x ∈ value (k+1) :: terms k at hx
    rcases List.mem_cons.mp hx with he | hm
    · subst x
      by_cases earlier : ∃ y ∈ terms k, p ∣ y
      · obtain ⟨y, hy, hpy⟩ := earlier
        have := ih y hy hpy
        omega
      · obtain ⟨c,hc⟩ := hd
        have h := first_multiple_bound k p c hp (fun y hy hpy => earlier ⟨y,hy,hpy⟩) hc
        omega
    · have := ih x hm hd
      omega

/-- Every odd prime factor of a positive-indexed term is smaller than its index. -/
theorem odd_prime_factor_lt_index {p n : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hn : 0 < n) (hd : p ∣ a n) : p < n := by
  rcases index_cases hn with rfl | rfl | ⟨k,rfl⟩
  · rw [a_one] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  · rw [a_two] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · rw [a_add_three] at hd
    exact prime_factor_in_prefix hp hodd k _ (mem_terms.2 (Or.inr ⟨k,le_rfl,rfl⟩)) hd

theorem odd_prime_not_fixed {p : ℕ} (hp : p.Prime) (hodd : 2 < p) : a p ≠ p := by
  intro he
  have hd : p ∣ a p := he.symm ▸ dvd_rfl
  exact (Nat.lt_irrefl _) (odd_prime_factor_lt_index hp hodd hp.pos hd)

private theorem preceding_primes (k : ℕ) (q : ℕ) (hq : q.Prime)
    (seen : ∃ x ∈ terms k, q ∣ x) (p : ℕ) (hp : p.Prime) (hlt : p < q) :
    ∃ x ∈ terms k, p ∣ x := by
  induction k with
  | zero =>
    have hq2 : 2 < q := lt_of_le_of_lt hp.two_le hlt
    obtain ⟨x,hx,hd⟩ := seen
    have h := prime_factor_in_prefix hq hq2 0 x hx hd
    omega
  | succ k ih =>
    by_cases before : ∃ x ∈ terms k, q ∣ x
    · obtain ⟨x,hx,hd⟩ := ih before
      exact ⟨x,List.mem_cons_of_mem _ hx,hd⟩
    · obtain ⟨x,hx,hd⟩ := seen
      change x ∈ value (k+1) :: terms k at hx
      rcases List.mem_cons.mp hx with e | hm
      · subst x
        obtain ⟨c,hc⟩ := hd
        obtain ⟨_,old,_⟩ := first_multiple_data k q c hq (fun z hz hqz => before ⟨z,hz,hqz⟩) hc
        exact ⟨p*c,List.mem_cons_of_mem _ (old p hp.pos hlt),dvd_mul_right p c⟩
      · exact False.elim (before ⟨x,hm,hd⟩)

/-- The first term containing a new prime `p` has exactly two distinct prime
factors. Its smaller prime factor was already shared by two preceding terms. -/
theorem first_prime_semiprime {k p : ℕ} (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) (hd : p ∣ next (terms k)) :
    ∃ q, q.Prime ∧ q < p ∧ next (terms k) = p*q ∧
      q ∣ (terms k).headD 0 ∧ (∃ z ∈ (terms k).tail, q ∣ z) ∧
      ∀ m, 0 < m → m < p → m*q ∈ terms k := by
  obtain ⟨c,he⟩ := hd
  obtain ⟨hc,old,q,hq,hqc,hqh,z,hz,hqz⟩ := first_multiple_data k p c hp fresh he
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hqprod : q ∣ p*q := dvd_mul_left q p
  have nf : p*q ∉ terms k := fun hh => fresh _ hh (dvd_mul_right p q)
  have hle := greedy hpos nf (gcd_gt_one hq.one_lt hqprod hqh hpos)
    ⟨z,hz,gcd_gt_one hq.one_lt hqprod hqz hpos⟩
  change next (terms k) ≤ p*q at hle
  rw [he] at hle
  have ce : c = q := le_antisymm (Nat.le_of_mul_le_mul_left hle hp.pos) (Nat.le_of_dvd (by omega) hqc)
  subst c
  have smaller : q < p := by
    by_contra! hh
    rcases lt_or_eq_of_le hh with lt | eq
    · obtain ⟨x,hx,hpx⟩ := preceding_primes k q hq ⟨z,List.mem_of_mem_tail hz,hqz⟩ p hp lt
      exact fresh _ hx hpx
    · exact fresh _ (List.mem_of_mem_tail hz) (eq ▸ hqz)
  exact ⟨q,hq,smaller,he,hqh,⟨z,hz,hqz⟩,old⟩

/-- The least prime factor of a head has an older witness, even at the first
appearance of a different prime divisor. -/
theorem old_minFac (k : ℕ) :
    ∃ z ∈ (terms k).tail, (value k).minFac ∣ z := by
  cases k with
  | zero => exact ⟨2, by decide, by decide⟩
  | succ k =>
    let p := (value (k+1)).minFac
    have pp := Nat.minFac_prime (ne_of_gt (value_gt_one (k+1)))
    have hd := Nat.minFac_dvd (value (k+1))
    change ∃ z ∈ terms k, p ∣ z
    by_contra h
    have fresh : ∀ z ∈ terms k, ¬ p ∣ z := fun z hz d => h ⟨z,hz,d⟩
    obtain ⟨q,hq,smaller,e,_,_,_⟩ := first_prime_semiprime pp fresh hd
    change value (k+1) = p*q at e
    have dq : q ∣ value (k+1) := e ▸ dvd_mul_left q p
    have lower := Nat.minFac_le_of_dvd hq.one_lt dq
    exact (not_lt_of_ge lower) smaller

private theorem terms_mono {i j x : ℕ} (ij : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, ij using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

private theorem later_unused {i j : ℕ} (ij : i < j) : value j ∉ terms i := by
  cases j with
  | zero => omega
  | succ j => exact fun h => (step j).1 (terms_mono (by omega : i ≤ j) h)

/-- Once a step crosses X, a later head at most X cannot have the same
least prime factor as the head of that step. -/
theorem charge_distinct {i j X : ℕ} (ij : i < j)
    (cross : X < value (i+1)) (below : value j ≤ X) :
    (value i).minFac ≠ (value j).minFac := by
  intro same
  let p := (value i).minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt (value_gt_one i))
  obtain ⟨z,hz,dz⟩ := old_minFac i
  have dj : p ∣ value j := by
    change (value i).minFac ∣ value j
    rw [same]
    exact Nat.minFac_dvd _
  have pos : 0 < value j := (value_gt_one j).trans' (by decide : 0 < 1)
  have le := greedy pos (later_unused ij)
    (gcd_gt_one hp.one_lt dj (Nat.minFac_dvd _) pos)
    ⟨z,hz,gcd_gt_one hp.one_lt dj dz pos⟩
  exact (not_lt_of_ge (le.trans below)) cross

/-- Any finite set of crossings starting from composite heads is bounded
by the number of primes through floor(sqrt X). No asymptotic assumption. -/
theorem composite_crossing_bound (X : ℕ) (indices : Finset ℕ)
    (crossings : ∀ k ∈ indices, value k ≤ X ∧ X < value (k+1) ∧ ¬ (value k).Prime) :
    indices.card ≤ X.sqrt.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn (fun k => (value k).minFac)
  · intro k hk
    obtain ⟨hle,_,hc⟩ := crossings k hk
    have pos : 0 < value k := (value_gt_one k).trans' (by decide : 0 < 1)
    have sq := (Nat.minFac_sq_le_self pos hc).trans hle
    apply Nat.mem_primesLE.2
    exact ⟨Nat.le_sqrt.mpr (by simpa [pow_two] using sq),
      Nat.minFac_prime (ne_of_gt (value_gt_one k))⟩
  · intro i hi j hj same
    rcases lt_trichotomy i j with lt | eq | gt
    · exact False.elim (charge_distinct lt (crossings i hi).2.1 (crossings j hj).1 same)
    · exact eq
    · exact False.elim (charge_distinct gt (crossings j hj).2.1 (crossings i hi).1 same.symm)

/-- For a path starting at or below the threshold, every downward
crossing can be paired with an upward crossing in the same prefix. -/
theorem balanced_crossings (f : ℕ → ℕ) (X t : ℕ) (start : f 0 ≤ X) :
    ((Finset.range t).filter (fun k => f k ≤ X ∧ X < f (k+1))).card =
    ((Finset.range t).filter (fun k => X < f k ∧ f (k+1) ≤ X)).card +
      (if X < f t then 1 else 0) := by
  induction t with
  | zero => simp [not_lt_of_ge start]
  | succ t ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have nu : t ∉ (Finset.range t).filter (fun k => f k ≤ X ∧ X < f (k+1)) := by simp
    have nd : t ∉ (Finset.range t).filter (fun k => X < f k ∧ f (k+1) ≤ X) := by simp
    have casesAt (y : ℕ) : (X < y ∧ ¬y ≤ X) ∨ (¬X < y ∧ y ≤ X) := by omega
    rcases casesAt (f t) with ⟨h,nh⟩ | ⟨h,nh⟩ <;>
      rcases casesAt (f (t+1)) with ⟨h',nh'⟩ | ⟨h',nh'⟩ <;>
      simp only [h,nh,h',nh',and_false,and_true,
        if_false,if_true,Finset.card_insert_of_notMem nu,Finset.card_insert_of_notMem nd] at * <;> omega

/-- While a positive even X is missing, an even head above X must return
to X or below. The older gcd witness is the seed 2. -/
theorem high_even_returns {k X : ℕ} (hX : 0 < X) (evenX : 2 ∣ X)
    (missing : X ∉ terms k) (evenHead : 2 ∣ value k) : value (k+1) ≤ X :=
  greedy hX missing (gcd_gt_one (by decide) evenX evenHead hX) (even_old hX evenX k)

/-- With an even X still unused at time t, the number of earlier high
even heads is bounded by all upward crossings of X in those t steps. -/
theorem high_evens_le_crossings (X t : ℕ) (start : 4 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) :
    ((Finset.range t).filter (fun k => X < value k ∧ 2 ∣ value k)).card ≤
    ((Finset.range t).filter (fun k => value k ≤ X ∧ X < value (k+1))).card := by
  have sub : ((Finset.range t).filter (fun k => X < value k ∧ 2 ∣ value k)) ⊆
      ((Finset.range t).filter (fun k => X < value k ∧ value (k+1) ≤ X)) := by
    intro k hk
    obtain ⟨mem,hi,ev⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨mem,hi,high_even_returns (by omega) evenX
      (fun used => missing (terms_mono (Finset.mem_range.mp mem).le used)) ev⟩
  rw [balanced_crossings value X t (by simpa [value_zero] using start)]
  exact (Finset.card_le_card sub).trans (Nat.le_add_right _ _)

/-- A purely finite criterion for the first multiple of a new prime to
be twice that prime. It compares actual counts of positive integers. -/
theorem first_double_of_prime_count {t p : ℕ} (hp : p.Prime)
    (fresh : ∀ x ∈ terms t, ¬p ∣ x) (divides : p ∣ next (terms t))
    (sparse : p.primeCounting < (p-1)/2 - p/3) :
    next (terms t) = 2*p := by
  classical
  obtain ⟨q,hq,lt,e,_,_,prior⟩ := first_prime_semiprime hp fresh divides
  by_cases eq : q = 2
  · simpa [eq,mul_comm] using e
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  have diff : 2*p ≠ p*q := by
    intro bad
    apply eq
    have eqprod : p*q = p*2 := bad.symm.trans (Nat.mul_comm _ _)
    exact Nat.eq_of_mul_eq_mul_left hp.pos eqprod
  have missing : 2*p ∉ terms (t+1) := by
    rw [terms,e]
    simpa only [List.mem_cons,not_or] using And.intro diff
      (fun used => fresh _ used (dvd_mul_left p 2))
  let low := Finset.Icc (p/3+1) ((p-1)/2)
  let high := (Finset.range (t+1)).filter (fun k => 2*p < value k ∧ 2 ∣ value k)
  let up := (Finset.range (t+1)).filter (fun k => value k ≤ 2*p ∧ 2*p < value (k+1))
  let atEven := fun i : ℕ => (2*i)*q
  have subset : low.image atEven ⊆ high.image value := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp hi
    have big : 2*p < atEven i := by
      have h := Nat.mul_le_mul_left (2*i) q3
      dsimp [atEven]
      omega
    have hprior := prior (2*i) (by omega) (by have := hp.two_le; omega)
    rcases mem_terms.mp hprior with (one | two) | ⟨k,hk,hval⟩
    · change atEven i = 1 at one
      have := hp.two_le
      omega
    · change atEven i = 2 at two
      have := hp.two_le
      omega
    · apply Finset.mem_image.mpr
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩,hval.symm⟩
      · exact hval ▸ big
      · rw [← hval]
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 i) q
  have inj : Function.Injective atEven := by
    intro i j h
    have left := Nat.mul_right_cancel hq.pos h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) left
  have loCount : (p-1)/2 - p/3 ≤ high.card := by
    have cards := (Finset.card_le_card subset).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ inj] at cards
    simpa [low,Nat.card_Icc] using cards
  have hiCount : high.card ≤ up.card := high_evens_le_crossings (2*p) (t+1)
    (by have := hp.two_le; omega) (dvd_mul_right 2 p) missing
  have upCount : up.card ≤ p.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun k => (value k).minFac)
    · intro k hk
      obtain ⟨kin,_⟩ := Finset.mem_filter.mp hk
      have kt : k ≤ t := by have := Finset.mem_range.mp kin; omega
      have prime := Nat.minFac_prime (ne_of_gt (value_gt_one k))
      apply Nat.mem_primesLE.mpr
      refine ⟨?_,prime⟩
      by_contra! large
      have earlier : value k ∈ terms t := mem_terms.mpr (.inr ⟨k,kt,rfl⟩)
      obtain ⟨x,hx,hd⟩ := preceding_primes t _ prime
        ⟨value k,earlier,Nat.minFac_dvd _⟩ p hp large
      exact fresh x hx hd
    · intro i hi j hj same
      obtain ⟨_,belowI,crossI⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,belowJ,crossJ⟩ := Finset.mem_filter.mp hj
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim (charge_distinct h crossI belowJ same)
      · exact h
      · exact False.elim (charge_distinct h crossJ belowI same.symm)
  exact False.elim (sparse.not_ge (loCount.trans (hiCount.trans upCount)))

private def allowance (j : ℕ) :=
  if (if j ≤ 89 then decide j.Prime else decide (j.Coprime (89 : ℕ).factorial))
  then 13-j.log2 else 0

private def blockSum : ℕ → ℕ → ℕ
  | 0, start => allowance start
  | k+1, start => blockSum k start + blockSum k (start + 2^k)

private theorem blockSum_eq (k start : ℕ) :
    blockSum k start = ∑ i ∈ Finset.range (2^k), allowance (start+i) := by
  induction k generalizing start with
  | zero => simp [blockSum]
  | succ k ih =>
    rw [blockSum,show 2^(k+1) = 2^k+2^k by ring,Finset.sum_range_add,ih,ih]
    simp [Nat.add_assoc]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem short_sum : blockSum 13 0 = 2296 := by decide +kernel

private theorem short_deficit :
    (∑ p ∈ Nat.primesLE 8191, (13 - p.log2)) ≤ 2296 := by
  have all : (∑ i ∈ Finset.range 8192, allowance i) = 2296 := by
    simpa [blockSum_eq] using short_sum
  rw [← all,Nat.primesLE_eq_filter_range,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases prime : j.Prime
  · by_cases small : j ≤ 89
    · simp [allowance,prime,small]
    · have cp : j.Coprime (89 : ℕ).factorial := prime.coprime_factorial_of_lt (by omega)
      simp only [if_pos prime,allowance,if_neg small,decide_eq_true cp,ite_true,le_refl]
  · simp [prime]

theorem first_double_large {t p : ℕ} (hp : p.Prime) (large : 14000 ≤ p)
    (fresh : ∀ x ∈ terms t, ¬p ∣ x) (divides : p ∣ next (terms t)) :
    next (terms t) = 2*p := by
  apply first_double_of_prime_count hp fresh divides
  have powerBound : 2^(∑ q ∈ Nat.primesLE p, q.log2) ≤ (2:ℕ)^(2*p) := calc
    _ = ∏ q ∈ Nat.primesLE p, 2^q.log2 := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ q ∈ Nat.primesLE p, q := Finset.prod_le_prod'
      (fun q hq => Nat.log2_self_le (Nat.mem_primesLE.mp hq).2.ne_zero)
    _ = primorial p := (primorial_eq_prod_primesLE p).symm
    _ ≤ 4^p := primorial_le_four_pow p
    _ = 2^(2*p) := by rw [pow_mul]; norm_num
  have weight := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powerBound
  have sub : Nat.primesLE 8191 ⊆ Nat.primesLE p := Nat.primesLE_mono (by omega)
  have same : (∑ q ∈ Nat.primesLE p, (13 - q.log2)) ≤ 2296 := by
    apply le_trans _ short_deficit
    apply le_of_eq
    apply (Finset.sum_subset sub _).symm
    intro q hq outside
    have prime := (Nat.mem_primesLE.mp hq).2
    have big : 8192 ≤ q := by
      by_contra! h
      exact outside (Nat.mem_primesLE.mpr ⟨by omega,prime⟩)
    have bits : 13 ≤ q.log2 := (Nat.le_log2 prime.ne_zero).2 big
    omega
  have weights : (∑ _q ∈ Nat.primesLE p, 13) ≤
      ∑ q ∈ Nat.primesLE p, (q.log2 + (13-q.log2)) := Finset.sum_le_sum (by intros; omega)
  simp only [Finset.sum_const,smul_eq_mul,Nat.primesLE_card_eq_primeCounting,
    Finset.sum_add_distrib] at weights
  omega

private def possiblyPrime (n : ℕ) : Bool :=
  if n ≤ 119 then decide n.Prime else decide (n.Coprime (119 : ℕ).factorial)

private theorem possible_of_prime {n : ℕ} (hp : n.Prime) : possiblyPrime n = true := by
  by_cases small : n ≤ 119
  · simp [possiblyPrime,small,hp]
  · have cp : n.Coprime (119 : ℕ).factorial := hp.coprime_factorial_of_lt (by omega)
    simp only [possiblyPrime,if_neg small,decide_eq_true cp]

private def sparseScan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, n, before =>
    let after := before + (if possiblyPrime n then 1 else 0)
    decide (n < 1141 ∨ after < (n-1)/2 - n/3) && sparseScan fuel (n+1) after

private theorem sparseScan_sound {fuel n before : ℕ} (count : n.primeCounting' ≤ before)
    (ok : sparseScan fuel n before = true) {p : ℕ} (lo : n ≤ p) (hi : p < n+fuel)
    (cut : 1141 ≤ p) : p.primeCounting < (p-1)/2 - p/3 := by
  induction fuel generalizing n before with
  | zero => omega
  | succ k ih =>
    simp only [sparseScan,Bool.and_eq_true,decide_eq_true_eq] at ok
    have step : (n+1).primeCounting' ≤ before+(if possiblyPrime n then 1 else 0) := by
      change Nat.count Nat.Prime (n+1) ≤ _
      rw [Nat.count_succ]
      change n.primeCounting' + _ ≤ _
      by_cases prime : n.Prime
      · simp [prime,possible_of_prime prime,count]
      · simp [prime]; omega
    by_cases same : n = p
    · subst p
      change (n+1).primeCounting' < _
      omega
    · exact ih step ok.2 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem sparse_scan_ok : sparseScan 14000 0 0 = true := by decide +kernel

theorem first_double_from_1141 {t p : ℕ} (hp : p.Prime) (large : 1141 ≤ p)
    (fresh : ∀ x ∈ terms t, ¬p ∣ x) (divides : p ∣ next (terms t)) :
    next (terms t) = 2*p := by
  by_cases big : 14000 ≤ p
  · exact first_double_large hp big fresh divides
  · apply first_double_of_prime_count hp fresh divides
    exact sparseScan_sound (by decide : Nat.primeCounting' 0 ≤ 0) sparse_scan_ok
      (Nat.zero_le _) (by omega) large

/-- Above 1141 squared an odd new value has only previously seen prime
divisors. This includes any hypothetical odd fixed point in that range. -/
theorem odd_large_already_seen {t p : ℕ} (hp : p.Prime)
    (divides : p ∣ next (terms t)) (oddValue : ¬2 ∣ next (terms t))
    (large : 1301881 ≤ next (terms t)) : ∃ x ∈ terms t, p ∣ x := by
  by_contra no
  have fresh : ∀ x ∈ terms t, ¬p ∣ x := fun x hx d => no ⟨x,hx,d⟩
  by_cases big : 1141 ≤ p
  · apply oddValue
    rw [first_double_from_1141 hp big fresh divides]
    exact dvd_mul_right _ _
  · obtain ⟨q,_,hlt,e,_⟩ := first_prime_semiprime hp fresh divides
    rw [e] at large
    have lim := Nat.mul_le_mul (by omega : p ≤ 1140) (by omega : q ≤ 1140)
    omega

end ShannonCrossings


/-! A bounded verifier for the actual two-witness A384275 rule.
Term hints propose the next value. A separate remainder equality
checks its eligibility and minimality, so a proposal failure cannot certify a prefix. -/
namespace ShannonPrefix
open OMA.S_oeis_a384275

private def tiles (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let t := tiles p k; t ||| (t <<< (2^k*p))

private theorem tiles_bit (p k i : ℕ) (hp : 0 < p) :
    (tiles p k).testBit i = true ↔ i < 2^k*p ∧ p ∣ i := by
  induction k generalizing i with
  | zero =>
    simp only [tiles, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, one_mul]
    constructor
    · rintro rfl; exact ⟨hp, dvd_zero _⟩
    · rintro ⟨h, d⟩
      by_contra ne
      exact h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) d)
  | succ k ih =>
    simp only [tiles, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    have dbl : 2^(k+1)*p = 2^k*p + 2^k*p := by ring
    rw [dbl]
    have block : p ∣ 2^k*p := dvd_mul_left _ _
    by_cases h : 2^k*p ≤ i
    · have hd : p ∣ i-2^k*p ↔ p ∣ i := Nat.dvd_sub_iff_left h block
      rw [hd]; omega
    · omega

private def multipleMask (cap p : ℕ) := tiles p ((cap/p).log2+1)

private theorem multiple_bit {cap p i : ℕ} (hp : 0 < p) (hi : i ≤ cap) :
    (multipleMask cap p).testBit i = true ↔ p ∣ i := by
  have lt : cap / p < 2^((cap/p).log2+1) := Nat.lt_log2_self
  have bound := (Nat.div_lt_iff_lt_mul hp).1 lt
  simp [multipleMask, tiles_bit _ _ _ hp, lt_of_le_of_lt hi bound]

private def primeMasks (cap : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => multipleMask cap p ||| primeMasks cap ps

private def headMask (cap h : ℕ) := primeMasks cap h.primeFactorsList

private theorem head_bit {cap h i : ℕ} (hh : 0 < h) (hi : i ≤ cap) :
    (headMask cap h).testBit i = true ↔ 1 < i.gcd h := by
  have aux (ps : List ℕ) (valid : ∀ p ∈ ps, 0 < p) :
      (primeMasks cap ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ i := by
    induction ps with
    | nil => simp [primeMasks]
    | cons p ps ih =>
      simp [primeMasks, multiple_bit (valid p (by simp)) hi,
        ih (fun j hj => valid j (by simp [hj]))]
  rw [headMask, aux _ (fun _ hmem => Nat.pos_of_mem_primeFactorsList hmem)]
  constructor
  · rintro ⟨p,hp,d⟩
    exact (Nat.prime_of_mem_primeFactorsList hp).one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hh) (Nat.dvd_gcd d (Nat.dvd_of_mem_primeFactorsList hp)))
  · intro hg
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    exact ⟨p,(Nat.mem_primeFactorsList hh.ne').2 ⟨hp,d.trans (Nat.gcd_dvd_right _ _)⟩,
      d.trans (Nat.gcd_dvd_left _ _)⟩

private def single (i : ℕ) := 1 <<< i

private theorem single_eq (i : ℕ) : single i = 2^i := by simp [single,Nat.shiftLeft_eq]

private def tripleTest (v free p : ℕ) : Bool :=
  decide (p < 5 ∨ 700 < p ∨ v = 2*p) || !(free.testBit (3*p)) || decide (v = 3*p)

private def verify (guess : ℕ → ℕ → ℕ) (cap cutoff : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, free, _ => (List.range (cutoff+1)).all (fun p => !(free.testBit (2*p))) &&
      (List.range 701).all (fun p => !(free.testBit (3*p)))
  | count+1, n, h, free, older =>
    let shared := headMask cap h
    let candidates := free &&& older &&& shared
    let v := guess n candidates
    decide (0 < v ∧ v ≤ cap) &&
      decide (candidates % (single (v+1)) = single v) &&
      decide (v = n ↔ n = 9) &&
      (v.primeFactorsList.all (fun p => (older ||| shared).testBit p || decide (v = 2*p)) &&
      v.primeFactorsList.all (tripleTest v free)) &&
      verify guess cap cutoff count (n+1) v (free ^^^ (single v)) (older ||| shared)

private theorem checked_bits {z v : ℕ} (h : z % 2^(v+1) = 2^v) {i : ℕ} (hi : i ≤ v) :
    z.testBit i = true ↔ i = v := by
  have e := congrArg (fun b : ℕ => b.testBit i) h
  simp [Nat.testBit_mod_two_pow,Nat.testBit_two_pow,show i < v+1 by omega] at e
  simp [e,eq_comm]

private theorem length_terms (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

-- The finite-prefix indexing argument also appears in the project's permutation proof.
private theorem index_head (k : ℕ) : a (k+3) = (terms k).headD 0 := by
  unfold a
  rw [List.getD_reverse _ (by rw [length_terms]; omega),length_terms]
  rw [show k+3+3-1-(k+3-1)=3 by omega]
  cases k <;> rfl

def IntroductionsFrom (cutoff k : ℕ) : Prop :=
  ∀ t, k ≤ t → ∀ p ≤ cutoff, p.Prime →
    (∀ x ∈ terms t, ¬p ∣ x) → p ∣ next (terms t) → next (terms t) = 2*p

def TriplesFrom (k : ℕ) : Prop :=
  ∀ t, k ≤ t → ∀ p, 5 ≤ p → p ≤ 700 → p.Prime → 2*p ∈ terms t →
    3*p ∉ terms t → p ∣ next (terms t) → next (terms t) = 3*p

private theorem prefix_mono {k t x : ℕ} (le : k ≤ t) (mem : x ∈ terms k) : x ∈ terms t := by
  induction t, le using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

private theorem divides_of_shared_prime {p x : ℕ} (hp : p.Prime) (hg : 1 < p.gcd x) : p ∣ x := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p x) with one | eq
  · omega
  · rw [← eq]; exact Nat.gcd_dvd_right _ _

private theorem verify_sound {guess : ℕ → ℕ → ℕ} {cap cutoff count k h free older : ℕ}
    (capCut : 2*cutoff ≤ cap) (capTriples : 2100 ≤ cap)
    (head : (terms k).headD 0 = h) (positive : 0 < h)
    (fresh : ∀ i ≤ cap, free.testBit i = true ↔ 0 < i ∧ i ∉ terms k)
    (old : ∀ i ≤ cap, older.testBit i = true ↔ ∃ x ∈ (terms k).tail, 1 < i.gcd x)
    (checked : verify guess cap cutoff count (k+4) h free older = true) :
    (∀ n, k+4 ≤ n → n < k+4+count → (a n = n ↔ n = 9)) ∧ IntroductionsFrom cutoff k ∧ TriplesFrom k := by
  induction count generalizing k h free older with
  | zero =>
    simp only [verify,Bool.and_eq_true] at checked
    have both := checked
    refine ⟨by omega,?_,?_⟩
    · intro t kt p pc hp never _
      have absent := List.all_eq_true.mp both.1 p (List.mem_range.mpr (by omega : p < cutoff+1))
      have early : 2*p ∈ terms k := by
        by_contra miss
        have bit := (fresh (2*p) (by omega)).2 ⟨by have := hp.pos; omega,miss⟩
        simp [bit] at absent
      exact False.elim (never _ (prefix_mono kt early) (dvd_mul_left _ _))
    · intro t kt p lo hi hp _ missing _
      have stop := List.all_eq_true.mp both.2 p (List.mem_range.mpr (by omega))
      have absent : 3*p ∉ terms k := fun m => missing (prefix_mono kt m)
      have bit := (fresh (3*p) (by omega)).2 ⟨by omega,absent⟩
      simp [bit] at stop
  | succ count ih =>
    let shared := headMask cap h
    let z := free &&& older &&& shared
    let v := guess (k+4) z
    change ((((decide (0 < v ∧ v ≤ cap) && decide (z % single (v+1) = single v)) &&
      decide (v = k+4 ↔ k+4 = 9)) &&
      (v.primeFactorsList.all (fun p => (older ||| shared).testBit p || decide (v = 2*p)) &&
       v.primeFactorsList.all (tripleTest v free))) &&
      verify guess cap cutoff count (k+4+1) v (free ^^^ single v) (older ||| shared)) = true at checked
    simp only [Bool.and_eq_true,decide_eq_true_eq,single_eq] at checked
    obtain ⟨⟨⟨⟨⟨hv,hcap⟩,bits⟩,fixed⟩,⟨introOK,tripleOK⟩⟩,rest⟩ := checked
    let s : Set ℕ := {i | 0 < i ∧ i ∉ terms k ∧ 1 < i.gcd ((terms k).headD 0) ∧
      ∃ x ∈ (terms k).tail, 1 < i.gcd x}
    have spec (i : ℕ) (hi : i ≤ cap) : z.testBit i = true ↔ i ∈ s := by
      simp only [z,shared,Nat.testBit_and,Bool.and_eq_true,fresh i hi,old i hi,
        head_bit positive hi,Set.mem_ofPred_eq,s,head]
      tauto
    have member : v ∈ s := (spec v hcap).1 ((checked_bits bits le_rfl).2 rfl)
    have exactNext : next (terms k) = v := by
      change sInf s = v
      apply le_antisymm (Nat.sInf_le member)
      by_contra! low
      have actual := (spec (sInf s) (low.le.trans hcap)).2 (Nat.sInf_mem ⟨v,member⟩)
      exact low.ne ((checked_bits bits low.le).1 actual)
    have step : terms (k+1) = v :: terms k := by rw [terms,exactNext]
    have later := ih (k := k+1) (h := v) (free := free ^^^ 2^v) (older := older ||| shared)
      (by simp [step]) hv
      (by
        intro i hi
        by_cases eq : v = i
        · subst i
          have unused := (fresh v hcap).2 ⟨hv,member.2.1⟩
          simp [step,Nat.testBit_xor,unused]
        · simp [step,Nat.testBit_xor,eq,Ne.symm eq,fresh i hi])
      (by
        intro i hi
        have split : (∃ x ∈ terms k, 1 < i.gcd x) ↔
            (∃ x ∈ (terms k).tail, 1 < i.gcd x) ∨ 1 < i.gcd ((terms k).headD 0) := by
          cases k <;> simp [terms,or_comm,or_assoc]
        simp only [step,List.tail_cons,Nat.testBit_or,Bool.or_eq_true,old i hi,shared,
          head_bit positive hi,split,head])
      rest
    refine ⟨?_,?_,?_⟩
    · intro n hn upper
      rcases eq_or_lt_of_le hn with eq | lt
      · subst n
        have val := index_head (k+1)
        change a (k+4) = next (terms k) at val
        rwa [val,exactNext]
      · exact later.1 n (by omega) (by omega)
    · intro t kt p pc hp never divides
      rcases eq_or_lt_of_le kt with eq | lt
      · subst t
        rw [exactNext] at divides ⊢
        have pmem := (Nat.mem_primeFactorsList hv.ne').2 ⟨hp,divides⟩
        have data := List.all_eq_true.mp introOK p pmem
        simp only [Nat.testBit_or,Bool.or_eq_true,decide_eq_true_eq] at data
        rcases data with ((earlier | last) | ok)
        · obtain ⟨x,hx,share⟩ := (old p (by omega)).1 earlier
          exact False.elim (never x (List.mem_of_mem_tail hx) (divides_of_shared_prime hp share))
        · have share := (head_bit positive (show p ≤ cap by omega)).1 last
          have existsHead : (terms k).headD 0 ∈ terms k := by cases k <;> simp [terms]
          rw [head] at existsHead
          exact False.elim (never h existsHead (divides_of_shared_prime hp share))
        · exact ok
      · exact later.2.1 t (by omega) p pc hp never divides
    · intro t kt p lo hi hp used missing divides
      rcases eq_or_lt_of_le kt with eq | lt
      · subst t
        rw [exactNext] at divides ⊢
        have pmem := (Nat.mem_primeFactorsList hv.ne').2 ⟨hp,divides⟩
        have data := List.all_eq_true.mp tripleOK p pmem
        have bit := (fresh (3*p) (by omega)).2 ⟨by omega,missing⟩
        have ne : v ≠ 2*p := fun e => member.2.1 (e ▸ used)
        simpa [tripleTest,not_lt_of_ge lo,not_lt_of_ge hi,ne,bit] using data
      · exact later.2.2 t (by omega) p lo hi hp used missing divides


private def unusedSeed (cap : ℕ) := (single (cap+1)-1) ^^^ 23

def prefixCheckWith (guess : ℕ → ℕ → ℕ) (cap cutoff count : ℕ) := verify guess cap cutoff count 4 4 (unusedSeed cap) (headMask cap 2)

theorem certified_prefix {guess : ℕ → ℕ → ℕ} {cap cutoff count : ℕ}
    (capCut : 2*cutoff ≤ cap) (capTriples : 2100 ≤ cap) (checked : prefixCheckWith guess cap cutoff count = true) :
    (∀ n, 0 < n → n ≤ count+3 → (a n = n ↔ n=1 ∨ n=2 ∨ n=9)) ∧ IntroductionsFrom cutoff 0 ∧ TriplesFrom 0 := by
  have seedFree (i : ℕ) (hi : i ≤ cap) : (unusedSeed cap).testBit i = true ↔
      0 < i ∧ i ∉ terms 0 := by
    have bit : (23 : ℕ).testBit i = true ↔ i=0 ∨ i=1 ∨ i=2 ∨ i=4 := by
      rw [show (23:ℕ) = 2^0 ||| 2^1 ||| 2^2 ||| 2^4 by decide]
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      omega
    by_cases on : (23 : ℕ).testBit i = true
    · have := bit.1 on
      simp [unusedSeed,single_eq,Nat.testBit_xor,on,show i < cap+1 by omega,terms]
      omega
    · have off : (23 : ℕ).testBit i = false := Bool.eq_false_iff.2 on
      have nope := mt bit.mpr on
      have pos : 0 < i := by omega
      have missing : i ∉ terms 0 := by
        change i ∉ [4,2,1]
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      simp [unusedSeed,single_eq,Nat.testBit_xor,off,show i < cap+1 by omega,pos,missing]
  have seedOld (i : ℕ) (hi : i ≤ cap) : (headMask cap 2).testBit i = true ↔
      ∃ x ∈ (terms 0).tail, 1 < i.gcd x := by
    simp [head_bit (by decide : 0 < 2) hi,terms]
  have outcome := verify_sound (k := 0) capCut capTriples rfl (by decide : 0 < 4) seedFree seedOld checked
  refine ⟨?_,outcome.2⟩
  intro n hn bound
  by_cases before : n < 4
  · interval_cases n <;> decide
  · have := outcome.1 n (by omega) (by omega)
    omega

/-- Packed term proposals are checked for eligibility and minimality at every step. -/
private def proposals : ℕ := 0xa2ad7c35fa1da17a26a22d6c35ba11a20d64359a0ba1aa16a12a10a09a1ea19a03a249e9a14a0fa28a1ba01a0ea0aa06a08a059fb9f1a009fed543559ff9f99fc9fa9f4a18a079e59f69f3a029c59ee9f89d79c19ed9f09bb9ea9e89e69ec9dd9d39e79e19db9e49e0d1c3479d59de9d69f29af9d49d29d09ce9d89d19df9b99cc9ca9c89c69c39bd9c99bf9c49c29da9cd9b39c09becf433d9b79ba9b89b69bc9a79b59e29cb99d9b49b2cec33b9b19cf9919b09aacdc3379a59a8cd433599f9a29a69979ab9959a099e9ae97399c99a99899699998b97d99298d98799098e98c98698a97f9a1967984982cac32b98199396d98098898397997e97aca432997b97597897697497096e97296f96196896c96996396696296a96595b96095ec7431d95795a95695295095495194b94e94a94694895393794593f95d93b91994c94793d942940c4c31393993c93a93893493293693392193092991f92e95894191392a92892693e93191792492091e91891692290d91491a90b90191592791191c8e7912c1430590f92d8f391090a90890c90991b8d190e8fb906902c043019038fd9008fe8fc8fa8f88f48f18f78ed8f28f0be42f98eb8ee8ea8e88e68e28e08de8da8d8bd42f58df8d38d98e38c98d68d28dc8ff8a18d0bbc2ef8cd8e58b78ce8c88c68d48cf8c58ca8c18c78d58b38c48b98ab8c08beb9c2e78b58af8bc8ba8f68d78998b8b8c2e38a98bb8b18b68b08ae8aa8a88a48b287d8a68a38a089e89c89a8c28878ac8a789389d88f881896b742dd89788b894892890b5c2d788588e88a8a289587b88888688489888d87788289186f88087e87887c87987f88986387687286e87a87586b87087386586cb3c2cf86d86786a86886686486085a85e855858b142c584f86184785485c85784d85285084e84c84a84884484684384983b84285684b83584083d85b81d83caf42bd83783a83883683283083e83982f83483182b82e86284580b82882682281f82581b82081eacc2b381980d81c81882d7ff81681281a8098147e581080e80880c81180380a8078137f980682a8177f1804800aac2ab8017fb7fe7fc7fa8027fd7f37f87f67f27f0a942a57ef7f57e77d97ee7e97ec7ea7e87e67e2a842a17e37dd7d77e07e47df7d57da7d87d67d47d07de7a97ce7ca7c87cb7c17b77c6a542957bf7c27c07be7d27c77b17bc7baa4c2937b97b37d17977b47b27c47bd7af7b67877b07ae7aaa3428d7a77ad7997a87a67a27a479b7c57ab79179ea1c2877957a179379aa0c28378979879679479078e7b87a577f7927817a377578c78a788a0428178377d7867847a076378277e77878077b78576f77a77777477277676777176b76e76a7687669dc27776575f78f73976475e77076975b76275d76c73375975c75a75875675275474d74a7489ac26b74175374973f7317467607257447427409a426973b73e73a73575074372d73873699426572f73272e72a72874e73d71b72c72974771973072b72172697c25f71d72071e71871671a71171472270171770d71271096425970b72371570770e70a95c2577056ff70870371c70f6f57027006fe6fc6f86f66f96ef6e56f49442516f36ed6e76fa6cb6f06ee92c24b6e16ea6e66f26eb6dd6e46e26e06de6da6d46d86db6d16c76d66cf6d26d06ce7066e96af6cc6c96d56bf6ca6c86e86d76b56c69042416c36b76bd6c28ec23b6b16c06be70c6e36916ba6b66b26b06b86b36a96b46a76c169b6ae6ac6aa8e42396ab6a56a86a46a269c8cc23369969f69568b69a69869669269e69768969068e6a066b68a6868b422d68769367168268468d67368067e67b67566f68167767c67a6a668f66167867667468867d66767267066e88c22366966c66a66866d65f66666065d66365965e66263765c87421d65765a65865665465265064c64e64b65164363564a64664864563b63164063e64263f63962d64f62963c63a63863262563062e62c62a62862662482c20b62162761962062261d61363660161e63360561c61a82420961b61560f6186165ed61261060e5ff5f560960c60a6086066026005fe60b5e95fa5f87f41fd5f75fd5ef5f65f25f45f16035dd5f05eb6045f95e35ee5ea5e85e15e65e47dc1f75e55df5e25de7cc1f35d95dc5da5d85d65ce5e05b15d05c75d35c55cc5d25d75bd5ca5c65c45c25c07ac1eb5c15bb5cd5c35b95be5ba79c1e75b55b85b65b45b05ae5b25af5a95b75a15ac5aa5a85a65a45c85595a35a059e77c1df59d59759a5985905a258d59b5a558359459158757d58c58a58e58b58558858658057559658956f57c57a74c1d357957357f57156357873c1cf56d5765727341cd56758255357056e56955f56a56856659257b54d5645627241c955b55e55c55a55656053555457e56b54555855554f55254a54c56153f55054b5415465427041c154354953353e54e54753954053d53753c6ec1bb53152b53a5385366dc1b752553453054853b52152e52a52653252d52352851d52452251951e6c41b151351c51a5185126bc1af50d51050e5204f751650f5055144ed50751f4f950c50850650250050a4df4fc5045014f34e54fa4fe4fb4f54f84f66941a54ef4f24f04ee4e868c1a34e94e34ec4e74e24dd4e04de4d64e64db4f14c34da4d74d14d44d24d84d34c94bb4d04ca6641994cb4c54ea4d94b74c84c64c44ce4a54c24c04be4bc4b84b64b44b26441914b34ad4bf4b54ab4b04ae4ac63418d4a74aa4a84a64a24ba4af4994a44b947b4a049e49b4a149748d49c49649849149f48549249048e61418548f48948c48a48848649547348448248047e47946f48347547c5fc17f47d47747a47649a4874614744724705ec17b47146b46e46a46846647846d45746246545b46045e5d417545f45945345c45a45845244b4674394505bc16f44d45643144e44c44744a44844644045143744443b43e43a44243d43343844142b43659c16743542f43243042e42c42a42658416142342941f42442257415d41742042842141341a41841641441256c15b41141d40341040e40b3f940540c40a4153ef4024004064013f73fe41e40d3eb3fc3fa3f83f65441513f34083dd3f43f23f03ee3ea3e73ed3e33d93e83e63e43e252c14b3e13ff3c13e03da3d63dc3e93d33de3d53db3cd3bf3d43cf3d23d03ce3c83cc3c93c33d83af3c63be3ca3c53bb3c03bd3ba3b84f413d3b73b13b64e41393ab3b43b23b04dc1373a539f3ae3aa3c23b539b3a83a63ac39d3a23a039e39a4cc1333993933983923963853a739139c3953a337d39038d38a38838238e38937f38438737938038636537b37e37637a37538136737449412536f37236b36137036e36c36937835336a36836236438334936636335d36035e35835c35735a34f35646c11b35135435046411934b34534e34a35234d34334834645411533f34234033e33c33a33833643c10f32d33932f33433243410d32733334131f33032c31732532a32832232432131b32034433130b31e31a32e32330d31841c10731531230f30931030e3163113073263192ff30c30a3083064041013033002fe2fa2fd2f32e92f82f63ec0fb2f12f72e13022fb2ed2f42f22f02ea2e62ee2eb2e52e22e82c92e02de2dc2d92df2d12c32d83c40f12d32d62da2d52e42bf2d23bc0ef2cd2c72d02ce2ec2db2b92ca2c82c62c42c22c02cb2b12be3a40e92bb2c12b72ad2bc2ba2b62b829b2b22b03940e52af2b52a72ae38c0e32a92ac2a82a32a62a42a22a029928f29e37c0df29d29a2982962922902aa29f28929429128b28e28a28829727528628428227f28527b27128027e27c27a27827234c0d327927326d27626f27d26327026e26826626a26726125b26426226c24d26031c0c725525e25a2563140c524f25825d24725225024e24923525324524c24a2483040c12432462422fc0bf23d24023e23823623224422723a23722923022a23423122522b23f21122823c22f2152222d40b521f22e20f22021e22622121721c21a2182cc0b321921321621220e21421b20521020d2031f92082b40ad20720120420220029c0a71f520a1ed1fe1fa2061ff1f11f81f61f41f01f21ef1fb1e11ee28c0a31e91ec1e81e61e21de1ea1e51db1e01dd1e31d51dc1da1d827409d1d71cb1d11d625c0971c51d41d21d01e41d91c31ce1ca1c62540951bf1c81b51cc1c71bd1c21c01be1ba1b81bc1b91ab19d1b21b61b31a91ae1b01a71aa1a81a622c08b1a11ad1971a222408919b1a419f19a19e18719819619219518b19018e20c08318918318c18a1881a019317918618218017e1fc07f17d18f16917c17718117317a17817617017417116b16e16c16a17216d16316816616215f16515714915e14f15915c15a1581c407115314d1561521b406d14715014e14814614416015513f14a14512b1421ac06b14113b14019c06713513e13a19406512f12913813613112715414312113213012e18406112312c12a12813412d11f12612211e12011d11711a11811616405910b11411211010610e1091130fd10810511110310a0f71040ff1021000fe14c0530f90f30fc0f813c04f0ed0f60f20fa0f50eb0f00e80e60ee0dd0ea0e70d10e40e20de1240490db0e10d70cd0dc0da11c0470d50cf0d80d60e00d90cb0d20d00ce0ca10c0430c90cc0bb0c60c40c20c80b90be0c00bd0ba0b80f403d0b70c30a90b60b40b20b00ec03b0b10ab0ae0a60aa0af0a10a80a50a209e0d403509f09909309c0980a009b0910960920bc02f08d08709008e0ac02b08108a08808609a08f07908408008c08507707e07a0a402907b07508207d07307807609402506f07207006e06c06a06606306905f05506406805b06207c01f05d06005e07401d05705105a05605804d05405205004b04e04a04805c01704504204003e04604103703c03a04c01303903f03103804401103303603202d03002e03400d02702a02602c00b02101b02402202002802301901e01a01801601c00701501201000e01400500f00900300c00a008006

private def propose (n _ : ℕ) := (proposals >>> (12*(n-4))) % 4096

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem checked : prefixCheckWith propose 3452 1140 2397 = true := by decide +kernel

theorem fixed_through_2400 {n : ℕ} (pos : 0 < n) (hn : n ≤ 2400) :
    a n = n ↔ n=1 ∨ n=2 ∨ n=9 := (certified_prefix (by decide) (by decide) checked).1 n pos hn

theorem first_double_small : IntroductionsFrom 1140 0 :=
  (certified_prefix (by decide) (by decide) checked).2.1

theorem triples_small : TriplesFrom 0 := (certified_prefix (by decide) (by decide) checked).2.2

end ShannonPrefix


namespace ShannonFixedPoints
open OMA.S_oeis_a384275

/-- Every prime that appears for the first time after the seed is introduced
at twice that prime, for the exact two-witness project sequence. -/
theorem first_multiple_is_double {k p : ℕ} (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬p ∣ x) (divides : p ∣ next (terms k)) :
    next (terms k) = 2*p := by
  by_cases large : 1141 ≤ p
  · exact ShannonCrossings.first_double_from_1141 hp large fresh divides
  · exact ShannonPrefix.first_double_small k (Nat.zero_le k) p (by omega) hp fresh divides

theorem odd_term_has_no_new_prime {k p : ℕ} (hp : p.Prime)
    (oddTerm : ¬2 ∣ next (terms k)) (divides : p ∣ next (terms k)) :
    ∃ x ∈ terms k, p ∣ x := by
  by_contra none
  have fresh := fun x hx d => none ⟨x,hx,d⟩
  apply oddTerm
  rw [first_multiple_is_double hp fresh divides]
  exact dvd_mul_right 2 p

end ShannonFixedPoints

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- Before a fresh prime p enters, an even number strictly between 2p and
3p is still available. Otherwise each of the p/2 even terms there requires
a different previous upward crossing. Those crossings are charged to
distinct odd primes strictly below p, of which there are fewer than p/2. -/
theorem fresh_even_gap {t p : ℕ} (hp : p.Prime) (fresh : ∀ x ∈ terms t, ¬ p ∣ x) :
    ∃ y, 2*p < y ∧ y < 3*p ∧ 2 ∣ y ∧ y ∉ terms t := by
  classical
  have ne2 : p ≠ 2 := by
    rintro rfl
    exact fresh 2 (List.mem_of_mem_tail (two_old t)) dvd_rfl
  have odd := hp.eq_two_or_odd.resolve_left ne2
  have ppos := hp.two_le
  have missing {k : ℕ} (hk : k ≤ t) : 2*p ∉ terms k :=
    fun hm => fresh _ (terms_mono hk hm) (dvd_mul_left _ _)
  let high := (Finset.range (t+1)).filter (fun k => 2*p < value k ∧ 2 ∣ value k)
  let down := (Finset.range (t+1)).filter (fun k => 2*p < value k ∧ value (k+1) ≤ 2*p)
  let up := (Finset.range (t+1)).filter (fun k => value k ≤ 2*p ∧ 2*p < value (k+1))
  have hsub : high ⊆ down := by
    intro k hk
    obtain ⟨kin,big,ev⟩ := Finset.mem_filter.mp hk
    have kt := Nat.le_of_lt_succ (Finset.mem_range.mp kin)
    exact Finset.mem_filter.mpr ⟨kin,big,high_even_returns (by omega)
      (dvd_mul_right 2 p) (missing kt) ev⟩
  have crossCount : high.card ≤ up.card := by
    have identity := balanced_crossings value (2*p) (t+1) (by rw [value_zero]; omega)
    change up.card = down.card + _ at identity
    exact (Finset.card_le_card hsub).trans (by omega)
  let r := fun k => (value k).minFac
  have charges {k : ℕ} (hk : k ∈ up) : 3 ≤ r k ∧ r k % 2 = 1 ∧ r k < p := by
    obtain ⟨kin,_,cross⟩ := Finset.mem_filter.mp hk
    have kt := Nat.le_of_lt_succ (Finset.mem_range.mp kin)
    have prime : (r k).Prime := Nat.minFac_prime (ne_of_gt (value_gt_one k))
    have d : r k ∣ value k := Nat.minFac_dvd _
    have earlier : value k ∈ terms t := mem_terms.mpr (.inr ⟨k,kt,rfl⟩)
    have notTwo : r k ≠ 2 := by
      intro eq
      rw [eq] at d
      exact cross.not_ge (high_even_returns (by omega) (dvd_mul_right 2 p) (missing kt) d)
    refine ⟨by have := prime.two_le; omega,prime.eq_two_or_odd.resolve_left notTwo,?_⟩
    rcases lt_trichotomy (r k) p with less | eq | more
    · exact less
    · exact False.elim (fresh _ earlier (eq ▸ d))
    · obtain ⟨x,hx,dx⟩ := preceding_primes t _ prime ⟨_,earlier,d⟩ p hp more
      exact False.elim (fresh x hx dx)
  have upper : up.card ≤ p/2-1 := by
    rw [← Finset.card_range (p/2-1)]
    apply Finset.card_le_card_of_injOn (fun k => r k / 2 - 1)
    · intro k hk
      obtain ⟨ge,par,lt⟩ := charges hk
      apply Finset.mem_range.mpr
      change r k / 2 - 1 < p / 2 - 1
      omega
    · intro i hi j hj same
      obtain ⟨g1,m1,_⟩ := charges hi
      obtain ⟨g2,m2,_⟩ := charges hj
      change r i / 2 - 1 = r j / 2 - 1 at same
      have eq : r i = r j := by omega
      obtain ⟨_,bi,ci⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,bj,cj⟩ := Finset.mem_filter.mp hj
      rcases lt_trichotomy i j with lt | e | gt
      · exact False.elim (charge_distinct lt ci bj eq)
      · exact e
      · exact False.elim (charge_distinct gt cj bi eq.symm)
  by_contra no
  let term := fun i => 2*(p+i+1)
  have subset : (Finset.range (p/2)).image term ⊆ high.image value := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have li := Finset.mem_range.mp hi
    have a : 2*p < term i := by dsimp [term]; omega
    have b : term i < 3*p := by dsimp [term]; omega
    have d : 2 ∣ term i := dvd_mul_right _ _
    have used : term i ∈ terms t := by
      by_contra absent
      exact no ⟨_,a,b,d,absent⟩
    rcases mem_terms.mp used with (one | two) | ⟨k,kt,hk⟩
    · omega
    · omega
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hk ▸ a,hk ▸ d⟩,hk.symm⟩
  have injective : Function.Injective term := by intro i j h; dsimp [term] at h; omega
  have lower := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ injective,Finset.card_range] at lower
  omega

/-- Each step has a single prime shared by the selected term, the current
head, and an earlier term. Consequently all its smaller positive multiples
were already present at selection. -/
theorem controlling_prime (k : ℕ) :
    ∃ q, q.Prime ∧ q ∣ value (k+1) ∧ q ∣ value k ∧
      (∃ x ∈ (terms k).tail, q ∣ x) ∧
      ∀ m, 0 < m → m < value (k+1) → q ∣ m → m ∈ terms k := by
  have old : ∃ q, q.Prime ∧ q ∣ value (k+1) ∧ q ∣ value k ∧
      ∃ x ∈ (terms k).tail, q ∣ x := by
    obtain ⟨p,hp,dn,dh⟩ := shared_prime (step k).2.1
    by_cases seen : ∃ x ∈ (terms k).tail, p ∣ x
    · exact ⟨p,hp,dn,dh,seen⟩
    cases k with
    | zero =>
      have d4 : p ∣ 2*2 := dh
      have d2 := (hp.dvd_mul.mp d4).elim id id
      exact False.elim (seen ⟨2,two_old 0,d2⟩)
    | succ t =>
      have fresh : ∀ x ∈ terms t, ¬p ∣ x := fun x hx d => seen ⟨x,hx,d⟩
      have head : value (t+1) = 2*p := ShannonFixedPoints.first_multiple_is_double hp fresh dh
      obtain ⟨y,lo,hi,ev,unused⟩ := fresh_even_gap hp fresh
      have available : y ∉ terms (t+1) := by
        change y ∉ value (t+1) :: terms t
        simp only [List.mem_cons,not_or,head]
        exact ⟨lo.ne',unused⟩
      have limit := (high_even_returns (by omega : 0 < y) ev available (head ▸ dvd_mul_right 2 p)).trans_lt hi
      obtain ⟨b,eq⟩ := dn
      have tiny : b < 3 := Nat.lt_of_mul_lt_mul_left
        (show p*b < p*3 by rw [← eq,Nat.mul_comm p 3]; exact limit)
      have nz := value_gt_one (t+1+1)
      have notOne : b ≠ 1 := by
        intro one
        have chosen : value (t+1+1) = p := by simpa [one] using eq
        obtain ⟨z,hz,share⟩ := (step (t+1)).2.2
        rw [chosen] at share
        obtain ⟨q,hq,dq,dz⟩ := shared_prime share
        have qp := (Nat.prime_dvd_prime_iff_eq hq hp).mp dq
        exact fresh z hz (qp ▸ dz)
      have bTwo : b = 2 := by
        rcases b with _ | b
        · simp [eq] at nz
        · omega
      have same : value (t+1+1) = value (t+1) := by rw [eq,bTwo,head,Nat.mul_comm p 2]
      exact False.elim ((step (t+1)).1 (mem_terms.mpr (.inr ⟨t+1,le_rfl,same⟩)))
  obtain ⟨q,hq,dn,dh,w,hw,dw⟩ := old
  refine ⟨q,hq,dn,dh,⟨w,hw,dw⟩,?_⟩
  intro m pos lt dm
  by_contra missing
  exact lt.not_ge (greedy pos missing (gcd_gt_one hq.one_lt dm dh pos)
    ⟨w,hw,gcd_gt_one hq.one_lt dm dw pos⟩)

end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- Immediately before the second occurrence of a prime factor p, the only
multiple of p in the prefix is 2p. -/
def SecondAt (k p : ℕ) : Prop :=
  2*p ∈ terms k ∧ (∀ x ∈ terms k, p ∣ x → x = 2*p) ∧ p ∣ value (k+1)

private theorem current_mem (k : ℕ) : value k ∈ terms k :=
  mem_terms.mpr (.inr ⟨k,le_rfl,rfl⟩)

private theorem head_not_older (k : ℕ) : value k ∉ (terms k).tail := by
  cases k with
  | zero => decide
  | succ k => exact (step k).1

/-- Because the controlling prime already has two witnesses, it cannot be
p at its second occurrence. The greedy choice is forced to 4p or q*p. -/
theorem second_form {k p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (second : SecondAt k p) :
    ∃ q, q.Prime ∧ q ≠ p ∧
      value (k+1) = (if q=2 then 4 else q)*p ∧
      ∀ m, 0 < m → m < value (k+1) → q ∣ m → m ∈ terms k := by
  obtain ⟨usedFirst,onlyP,dn⟩ := second
  obtain ⟨q,hq,dq,dh,⟨w,hw,dw⟩,smaller⟩ := controlling_prime k
  have different : q ≠ p := by
    rintro rfl
    have head := onlyP (value k) (current_mem k) dh
    have older := onlyP w (List.mem_of_mem_tail hw) dw
    exact head_not_older k ((head.trans older.symm) ▸ hw)
  have avail (m : ℕ) (dp : p ∣ m) (ne : m ≠ 2*p) : m ∉ terms k :=
    fun used => ne (onlyP _ used dp)
  have pos := hp.pos
  have yn : 0 < value (k+1) := (value_gt_one _).trans' (by decide : 0 < 1)
  have notFirst : value (k+1) ≠ 2*p := fun eq => (step k).1 (eq ▸ usedFirst)
  refine ⟨q,hq,different,?_,smaller⟩
  by_cases isTwo : q=2
  · subst q
    change value (k+1) = 4*p
    have free := avail (4*p) (dvd_mul_left _ _) (by omega)
    have upper : value (k+1) ≤ 4*p := by
      by_contra! lt
      exact free (smaller _ (by omega) lt (by exact ⟨2*p,by ring⟩))
    obtain ⟨b,e⟩ := dn
    have eb : 2 ∣ b := (Nat.prime_two.dvd_mul.mp (e ▸ dq)).resolve_left
      (fun de => (by omega : (2:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp de))
    have cap : b ≤ 4 := Nat.le_of_mul_le_mul_left
      (show p*b ≤ p*4 by rw [← e,Nat.mul_comm p 4]; exact upper) pos
    have b0 : b ≠ 0 := by rintro rfl; simp [e] at yn
    have b2 : b ≠ 2 := by rintro rfl; exact notFirst (e.trans (Nat.mul_comm _ _))
    have four : b=4 := by omega
    rw [e,four,mul_comm]
  · simp only [if_neg isTwo]
    have ne : q*p ≠ 2*p := fun e => isTwo (Nat.mul_right_cancel pos e)
    have free := avail (q*p) (dvd_mul_left _ _) ne
    have upper : value (k+1) ≤ q*p := by
      by_contra! lt
      exact free (smaller _ (Nat.mul_pos hq.pos pos) lt (dvd_mul_right _ _))
    exact le_antisymm upper (Nat.le_of_dvd yn (((Nat.coprime_primes hq hp).2 different).mul_dvd_of_dvd_of_dvd dq dn))

/-- If the second multiple is selected through 3, the next two terms are
p and 4p. This identifies the complete local pattern needed to count
prime-headed upward crossings. -/
theorem after_second_three {k p : ℕ} (hp : p.Prime) (big : 5 ≤ p)
    (second : SecondAt k p) (atThree : value (k+1) = 3*p)
    (smaller : ∀ m, 0 < m → m < 3*p → 3 ∣ m → m ∈ terms k) :
    value (k+2) = p ∧ value (k+3) = 4*p := by
  obtain ⟨used,onlyP,_⟩ := second
  have pp := hp.pos
  have pre : terms (k+1) = 3*p :: terms k := by change value (k+1) :: terms k = _; rw [atThree]
  have pAvailable : p ∉ terms (k+1) := by
    rw [pre,List.mem_cons]
    rintro (e | earlier)
    · omega
    · have := onlyP p earlier dvd_rfl; omega
  have preDiv : p ∣ value (k+1) := atThree ▸ dvd_mul_left _ _
  have le := greedy pp pAvailable (gcd_gt_one hp.one_lt dvd_rfl preDiv pp)
    ⟨2*p,used,gcd_gt_one hp.one_lt dvd_rfl (dvd_mul_left _ _) pp⟩
  change value (k+2) ≤ p at le
  have pos : 0 < value (k+2) := (value_gt_one _).trans' (by decide : 0 < 1)
  obtain ⟨q,hq,dq,dh⟩ := shared_prime (step (k+1)).2.1
  rw [atThree] at dh
  have eqp : value (k+2) = p := by
    apply le_antisymm le
    rcases hq.dvd_mul.mp dh with d3 | dp
    · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d3
      have old := smaller _ pos (by omega) (e ▸ dq)
      exact False.elim ((step (k+1)).1 (List.mem_cons_of_mem _ old))
    · have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp dp
      exact Nat.le_of_dvd pos (e ▸ dq)
  have pre' : terms (k+2) = p :: 3*p :: terms k := by
    change value (k+2) :: terms (k+1) = _
    rw [eqp,pre]
  have avail : 4*p ∉ terms (k+2) := by
    simp only [pre',List.mem_cons,not_or]
    refine ⟨by omega,by omega,?_⟩
    intro hm
    have := onlyP _ hm (dvd_mul_left p 4)
    omega
  have fourPos : 0 < 4*p := by omega
  have fourP : p ∣ 4*p := dvd_mul_left _ _
  have upper : value (k+3) ≤ 4*p := greedy fourPos avail
    (gcd_gt_one hp.one_lt fourP (eqp ▸ dvd_rfl) fourPos)
    ⟨2*p,(List.mem_cons_of_mem _ used),gcd_gt_one hp.one_lt fourP (dvd_mul_left _ _) fourPos⟩
  obtain ⟨s,hs,ds,dsHead⟩ := shared_prime (step (k+2)).2.1
  rw [eqp] at dsHead
  have sp := (Nat.prime_dvd_prime_iff_eq hs hp).mp dsHead
  obtain ⟨b,e⟩ : p ∣ value (k+3) := sp ▸ ds
  have cap : b ≤ 4 := Nat.le_of_mul_le_mul_left (show p*b ≤ p*4 by
    rw [← e,Nat.mul_comm p 4]; exact upper) pp
  refine ⟨eqp,?_⟩
  have nused := (step (k+2)).1
  change value (k+3) ∉ terms (k+2) at nused
  rw [pre',e] at nused
  have pos' : 0 < p*b := e ▸ ((value_gt_one (k+3)).trans' (by decide : 0 < 1))
  have b1 : b ≠ 1 := by rintro rfl; exact nused (by simp)
  have b2 : b ≠ 2 := by rintro rfl; exact nused (by simp [Nat.mul_comm p 2,used])
  have b3 : b ≠ 3 := by rintro rfl; exact nused (by simp [Nat.mul_comm p 3])
  have b0 : b ≠ 0 := by rintro rfl; simp at pos'
  have four : b = 4 := by omega
  rw [e,four,Nat.mul_comm]

end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

def TripleAt (k p : ℕ) : Prop :=
  value (k+1) = 3*p ∧ value (k+2) = p ∧ value (k+3) = 4*p ∧
    ∀ m, 0 < m → m < 3*p → 3 ∣ m → m ∈ terms k

private theorem triple_of_eq {k p : ℕ} (hp : p.Prime) (big : 5 ≤ p)
    (s : SecondAt k p) (eq : value (k+1) = 3*p) : TripleAt k p := by
  obtain ⟨q,hq,_,form,smaller⟩ := second_form hp big s
  have q3 : q=3 := by
    rw [eq] at form
    have h := Nat.mul_right_cancel hp.pos form
    by_cases q2 : q=2 <;> simp_all
  rw [q3,eq] at smaller
  obtain ⟨a,b⟩ := after_second_three hp big s eq smaller
  exact ⟨eq,a,b,smaller⟩

private theorem three_missing {k p : ℕ} (hp : p.Prime) (s : SecondAt k p) : 3*p ∉ terms k := by
  intro h
  have := s.2.1 _ h (dvd_mul_left p 3)
  have := hp.pos
  omega

theorem triple_small {k p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 700)
    (s : SecondAt k p) : TripleAt k p := by
  apply triple_of_eq hp lo s
  exact ShannonPrefix.triples_small k (Nat.zero_le k) p lo hi hp s.1 (three_missing hp s) s.2.2

private theorem value_injective : Function.Injective value := by
  intro i j same
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (later_unused lt (same ▸ current_mem i))
  · exact eq
  · exact False.elim (later_unused gt (same ▸ current_mem j))

private theorem previous_second_by {i s : ℕ} (sp : s.Prime) (big : 5 ≤ s)
    (factor : s ∣ value i) (different : value i ≠ 2*s) :
    ∃ m < i, SecondAt m s := by
  classical
  let P := fun j => s ∣ value j ∧ value j ≠ 2*s
  have atI : P i := ⟨factor,different⟩
  have ex : ∃ j, P j := ⟨i,atI⟩
  let j := Nat.find ex
  have spec : P j := Nat.find_spec ex
  have ji : j ≤ i := Nat.find_min' ex atI
  have nz : j ≠ 0 := by
    intro z
    have d := spec.1
    rw [z,value_zero] at d
    have := Nat.le_of_dvd (by decide : 0 < 4) d
    omega
  obtain ⟨m,em⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
  have only (x : ℕ) (hx : x ∈ terms m) (dx : s ∣ x) : x=2*s := by
    rcases mem_terms.mp hx with (one | two) | ⟨u,um,v⟩
    · subst x; have := Nat.le_of_dvd (by decide : 0 < 1) dx; omega
    · subst x; have := Nat.le_of_dvd (by decide : 0 < 2) dx; omega
    · by_contra ne
      have hit : P u := by
        change s ∣ value u ∧ value u ≠ 2*s
        rw [← v]
        exact ⟨dx,ne⟩
      have early : j ≤ u := Nat.find_min' ex hit
      omega
  have atM : P (m+1) := em ▸ spec
  have present : 2*s ∈ terms m := by
    by_contra miss
    have fresh : ∀ x ∈ terms m, ¬s ∣ x := fun x hx dx => miss ((only x hx dx) ▸ hx)
    exact atM.2 (ShannonFixedPoints.first_multiple_is_double sp fresh atM.1)
  exact ⟨m,by omega,present,only,atM.1⟩

private theorem previous_second {i s : ℕ} (sp : s.Prime) (big : 5 ≤ s) (head : value i = s) :
    ∃ m < i, SecondAt m s := previous_second_by sp big (head ▸ dvd_rfl) (by omega)

/-- Locate a prime-valued head relative to the first prior second occurrence.
This permits strong induction in chronological order, without assuming
second occurrences take place in increasing prime order. -/
private theorem prime_head_trace {t i p s : ℕ} (it : i ≤ t) (pp : p.Prime)
    (second : SecondAt t p) (sp : s.Prime) (big : 5 ≤ s) (head : value i = s)
    (earlier : ∀ j < t, ∀ u, u.Prime → 5 ≤ u → SecondAt j u → TripleAt j u) :
    s < p ∧ value (i+1) = 4*s := by
  obtain ⟨m,mi,secondS⟩ := previous_second sp big head
  have pat := earlier m (by omega) s sp big secondS
  have timing := value_injective (head.trans pat.2.1.symm)
  have sm : s < p := by
    by_contra! wrong
    rcases eq_or_lt_of_le wrong with eq | lt
    · have seen := terms_mono it (current_mem i)
      rw [head,← eq] at seen
      have := second.2.1 _ seen dvd_rfl
      have := pp.pos
      omega
    · have used := pat.2.2.2 (3*p) (by have := pp.pos; omega) (by omega) (dvd_mul_right _ _)
      exact three_missing pp second (terms_mono (by omega : m ≤ t) used)
  exact ⟨sm,timing ▸ pat.2.2.1⟩

private theorem pi_half (n : ℕ) : n.primeCounting ≤ n/2+1 := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Finset.card_range (n/2+1)]
  let code := fun p : ℕ => if p=2 then 0 else p/2
  apply Finset.card_le_card_of_injOn code
  · intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_range.mpr
    dsimp [code]
    split <;> omega
  · intro p hp q hq same
    obtain ⟨_,pp⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨_,qp⟩ := Nat.mem_primesLE.mp hq
    have := pp.two_le
    have := qp.two_le
    rcases pp.eq_two_or_odd with e | e <;> rcases qp.eq_two_or_odd with e' | e'
    all_goals dsimp [code] at same; split_ifs at same <;> omega

private def rankSix (s : ℕ) : ℕ := 2*(s/6) + (if s%6=5 then 1 else 0)

private theorem residues_six {s : ℕ} (prime : s.Prime) (big : 5 ≤ s) : s%6=1 ∨ s%6=5 := by
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  have nd : ¬ 3 ∣ s := fun d => (by omega : (3:ℕ) ≠ s)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
  omega

private theorem second_up_bound {t p : ℕ} (pp : p.Prime) (second : SecondAt t p)
    (earlier : ∀ j < t, ∀ u, u.Prime → 5 ≤ u → SecondAt j u → TripleAt j u) :
    ((Finset.range (t+1)).filter (fun k => value k ≤ 3*p ∧ 3*p < value (k+1))).card ≤
      (3*p).sqrt/2 + p/12 + 7 := by
  classical
  let up := (Finset.range (t+1)).filter (fun k => value k ≤ 3*p ∧ 3*p < value (k+1))
  let comp := up.filter (fun k => ¬(value k).Prime)
  let pr := up.filter (fun k => (value k).Prime)
  have split : pr.card+comp.card=up.card := Finset.card_filter_add_card_filter_not _
  have cb : comp.card ≤ (3*p).sqrt/2+1 := by
    apply le_trans (composite_crossing_bound (3*p) comp ?_) (pi_half _)
    intro k hk
    obtain ⟨inUp,npr⟩ := Finset.mem_filter.mp hk
    obtain ⟨_,le,lt⟩ := Finset.mem_filter.mp inUp
    exact ⟨le,lt,npr⟩
  let offset := p/4-1
  let code := fun k => if value k < 5 then value k - 2 else 2 + (rankSix (value k) - offset)
  have info {k} (hk : k ∈ pr) :
      value k = 2 ∨ value k = 3 ∨
      (5 ≤ value k ∧ (value k % 6 = 1 ∨ value k % 6 = 5) ∧
       3*p < 4*value k ∧ value k < p) := by
    obtain ⟨inUp,prime⟩ := Finset.mem_filter.mp hk
    obtain ⟨time,_,cross⟩ := Finset.mem_filter.mp inUp
    by_cases big : 5 ≤ value k
    · have tr := prime_head_trace (Nat.le_of_lt_succ (Finset.mem_range.mp time)) pp second
        prime big rfl earlier
      exact .inr (.inr ⟨big,residues_six prime big,tr.2 ▸ cross,tr.1⟩)
    · have := prime.two_le
      have := prime.eq_two_or_odd
      omega
  have floorBound {s : ℕ} (res : s%6=1 ∨ s%6=5) (lo : 3*p < 4*s) (hi : s < p) :
      offset ≤ rankSix s ∧ rankSix s ≤ p/3 := by
    dsimp [offset,rankSix]
    split <;> omega
  have pb : pr.card ≤ p/12+6 := by
    rw [← Finset.card_range (p/12+6)]
    apply Finset.card_le_card_of_injOn code
    · intro k hk
      apply Finset.mem_range.mpr
      rcases info hk with a | a | ⟨ge,res,lo,hi⟩
      · simp [code,a]
      · simp [code,a]
      · have h := floorBound res lo hi
        simp only [code,if_neg (not_lt_of_ge ge)]
        dsimp [offset] at *
        omega
    · intro i hi j hj same
      apply value_injective
      have left := info hi
      have right := info hj
      change (if value i < 5 then value i-2 else 2+(rankSix (value i)-offset)) =
        (if value j < 5 then value j-2 else 2+(rankSix (value j)-offset)) at same
      rcases left with l | l | ⟨gl,rl,ll,hl⟩ <;>
        rcases right with r | r | ⟨gr,rr,lr,hr⟩
      all_goals try (split_ifs at same <;> omega)
      have fl := floorBound rl ll hl
      have fr := floorBound rr lr hr
      simp only [if_neg (not_lt_of_ge gl),if_neg (not_lt_of_ge gr)] at same
      dsimp [rankSix] at *
      split_ifs at same <;> omega
  change up.card ≤ _
  omega


private theorem second_down_bound {t p : ℕ} (pp : p.Prime) (big : 5 ≤ p)
    (second : SecondAt t p) :
    ((Finset.range (t+1)).filter (fun k => 3*p < value k ∧ 3 ∣ value k)).card ≤
    ((Finset.range (t+1)).filter (fun k => value k ≤ 3*p ∧ 3*p < value (k+1))).card := by
  rw [balanced_crossings value (3*p) (t+1) (by rw [value_zero]; omega)]
  apply le_trans (Finset.card_le_card ?_) (Nat.le_add_right _ _)
  intro k hk
  obtain ⟨time,high,div⟩ := Finset.mem_filter.mp hk
  have kt : k ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp time)
  refine Finset.mem_filter.mpr ⟨time,high,?_⟩
  have pos : 0 < 3*p := by omega
  apply greedy pos (fun h => three_missing pp second (terms_mono kt h))
    (gcd_gt_one Nat.prime_three.one_lt (dvd_mul_right _ _) div pos)
  cases k with
  | zero => rw [value_zero] at high; omega
  | succ m =>
    by_contra failure
    have fresh (x : ℕ) (mem : x ∈ terms m) (dx : 3 ∣ x) : False :=
      failure ⟨x,mem,gcd_gt_one Nat.prime_three.one_lt (dvd_mul_right _ _) dx pos⟩
    have e := ShannonFixedPoints.first_multiple_is_double Nat.prime_three fresh div
    change value (m+1) = _ at e
    omega

private theorem second_low_bound {t p q : ℕ} (pp : p.Prime) (big : 5 ≤ p)
    (second : SecondAt t p) (hq : q.Prime)
    (form : value (t+1) = (if q=2 then 4 else q)*p)
    (smaller : ∀ m, 0 < m → m < value (t+1) → q ∣ m → m ∈ terms t) :
    (if q=2 then (2*p-1)/3 else (p-1)/3) - p/q ≤
    ((Finset.range (t+1)).filter (fun k => value k ≤ 3*p ∧ 3*p < value (k+1))).card := by
  classical
  let limit := if q=2 then (2*p-1)/3 else (p-1)/3
  let low := Finset.Icc (p/q+1) limit
  let high := (Finset.range (t+1)).filter (fun k => 3*p < value k ∧ 3 ∣ value k)
  let term := fun i : ℕ => (3*i)*q
  have subset : low.image term ⊆ high.image value := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo,cap⟩ := Finset.mem_Icc.mp hi
    have iq := (Nat.div_lt_iff_lt_mul hq.pos).mp (show p/q < i by omega)
    have above : 3*p < term i := by simpa [term,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left iq (by decide : 0 < 3)
    have below : term i < value (t+1) := by
      rw [form]
      by_cases two : q=2
      · simp only [limit,two,if_true] at cap
        simp only [term,two,if_true]
        omega
      · simp only [limit,if_neg two] at cap
        simp only [term,if_neg two]
        rw [Nat.mul_comm q p]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
    have used := smaller (term i) (by omega) below (dvd_mul_left _ _)
    rcases mem_terms.mp used with (one | two) | ⟨k,kt,hk⟩
    · omega
    · omega
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hk ▸ above,hk ▸ dvd_mul_of_dvd_left (dvd_mul_right 3 i) q⟩,hk.symm⟩
  have injective : Function.Injective term := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (Nat.mul_right_cancel hq.pos h)
  have lower := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ injective] at lower
  have count : limit - p/q ≤ high.card := by simpa [low,Nat.card_Icc] using lower
  exact count.trans (second_down_bound pp big second)

private theorem root_bound {p : ℕ} (big : 700 < p) : 30*(3*p).sqrt ≤ 2*p := by
  have sq := Nat.sqrt_le (3*p)
  have cap := Nat.mul_le_mul_left p (show 675 ≤ p by omega)
  by_contra! bad
  have prod := Nat.mul_self_lt_mul_self bad
  nlinarith

/-- At the second appearance of any prime p ≥ 5 as a divisor, the
three successive sequence terms are 3p, p and 4p. All smaller positive
multiples of three have already appeared before this triple. -/
theorem second_prime_pattern (t : ℕ) :
    ∀ p, p.Prime → 5 ≤ p → SecondAt t p → TripleAt t p := by
  induction t using Nat.strong_induction_on with
  | h t earlier =>
    intro p pp big second
    by_cases small : p ≤ 700
    · exact triple_small pp big small second
    apply triple_of_eq pp big second
    have upper := second_up_bound pp second earlier
    obtain ⟨q,hq,_,form,smaller⟩ := second_form pp big second
    by_cases three : q=3
    · simpa [three] using form
    have lower := (second_low_bound pp big second hq form smaller).trans upper
    have root := root_bound (by omega : 700 < p)
    by_cases two : q=2
    · simp only [two,if_true] at lower
      omega
    · simp only [if_neg two] at lower
      have odd := hq.eq_two_or_odd.resolve_left two
      have five : 5 ≤ q := by have := hq.two_le; omega
      have div := Nat.div_le_div_left five (by decide : 0 < 5) (a := p)
      omega

/-- For any prime value s ≥ 5, identify its neighbors and certify that
all positive multiples of 3 below its predecessor appeared earlier. -/
theorem prime_neighbors {i s : ℕ} (sp : s.Prime) (big : 5 ≤ s) (head : value i = s) :
    ∃ m, i = m+2 ∧ TripleAt m s := by
  obtain ⟨m,_,second⟩ := previous_second sp big head
  have pat := second_prime_pattern m s sp big second
  exact ⟨m,value_injective (head.trans pat.2.1.symm),pat⟩

end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

private def eligible (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l ∧ 1 < m.gcd (l.headD 0)) && l.tail.any (fun x => 1 < m.gcd x)

private theorem concrete_next (l : List ℕ) (v : ℕ) (yes : eligible l v = true)
    (least : ∀ i : Fin v, eligible l i = false) : next l = v := by
  let S := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < m.gcd (l.headD 0) ∧ ∃ x ∈ l.tail, 1 < m.gcd x}
  have eq (m : ℕ) : eligible l m = true ↔ m ∈ S := by
    simp [eligible,S,and_assoc]
  change sInf S = v
  apply le_antisymm (Nat.sInf_le ((eq v).mp yes))
  by_contra! lt
  have hit := (eq _).mpr (Nat.sInf_mem (show S.Nonempty from ⟨v,(eq v).mp yes⟩))
  have miss := least ⟨sInf S,lt⟩
  simp [hit] at miss

private theorem head_three : value 5 = 3 := by
  have s (k : ℕ) : terms (k+1) = next (terms k) :: terms k := rfl
  have t0 : terms 0 = [4,2,1] := rfl
  have t1 : terms 1 = [6,4,2,1] := by rw [s 0,t0,concrete_next _ 6 (by decide) (by decide)]
  have t2 : terms 2 = [8,6,4,2,1] := by rw [s 1,t1,concrete_next _ 8 (by decide) (by decide)]
  have t3 : terms 3 = [10,8,6,4,2,1] := by rw [s 2,t2,concrete_next _ 10 (by decide) (by decide)]
  have t4 : terms 4 = [12,10,8,6,4,2,1] := by rw [s 3,t3,concrete_next _ 12 (by decide) (by decide)]
  change next (terms 4) = 3
  rw [t4]
  exact concrete_next _ 3 (by decide) (by decide)

/-- Even heads above an as-yet unused even X each require a distinct
upward crossing that already took place strictly before that head. -/
private theorem even_count {t X : ℕ} (start : 4 ≤ X) (evenX : 2 ∣ X) (missing : X ∉ terms t) :
    ((Finset.range (t+1)).filter (fun k => X < value k ∧ 2 ∣ value k)).card ≤
    ((Finset.range t).filter (fun k => value k ≤ X ∧ X < value (k+1))).card := by
  have init : value 0 ≤ X := by rwa [value_zero]
  rw [balanced_crossings value X t init]
  let P := fun k => X < value k ∧ 2 ∣ value k
  have sub : (Finset.range t).filter P ⊆
      (Finset.range t).filter (fun k => X < value k ∧ value (k+1) ≤ X) := by
    intro k hk
    obtain ⟨idx,hi,ev⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨idx,hi,high_even_returns (by omega) evenX
      (fun h => missing (terms_mono (Finset.mem_range.mp idx).le h)) ev⟩
  have bound := Finset.card_le_card sub
  change ((Finset.range (t+1)).filter P).card ≤ _
  rw [Finset.range_add_one,Finset.filter_insert]
  have absent : t ∉ (Finset.range t).filter P := by simp
  by_cases last : P t
  · rw [if_pos last,Finset.card_insert_of_notMem absent,if_pos last.1]
    omega
  · rw [if_neg last]
    omega

private theorem prime_crossing_step {k X : ℕ} (start : 10 ≤ X)
    (prime : (value k).Prime) (above : X < value (k+1)) :
    5 ≤ value k ∧ value (k+1) = 4*value k := by
  have notTwo : value k ≠ 2 := fun eq => head_not_older k (eq ▸ two_old k)
  have notThree : value k ≠ 3 := by
    intro eq
    have time := value_injective (eq.trans head_three.symm)
    have nine : value (5+1) = 9 := by
      rw [← a_add_three]
      exact (ShannonPrefix.fixed_through_2400 (by decide) (by decide : 9 ≤ 2400)).mpr (by simp)
    rw [time,nine] at above
    omega
  have big : 5 ≤ value k := by have := prime.eq_two_or_odd; have := prime.two_le; omega
  obtain ⟨m,timing,pat⟩ := prime_neighbors prime big rfl
  have eq : value (k+1) = 4*value k := by
    calc value (k+1) = value (m+3) := by rw [timing]
         _ = 4*value k := pat.2.2.1
  exact ⟨big,eq⟩

/-- Count selected even values above X. Each prime-headed crossing that
does not itself produce a selected value can be canceled with its even
successor. The remaining prime heads belong to the supplied finite set. -/
private theorem selected_evens {t X : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (P : ℕ → Prop) [DecidablePred P] (exceptions : Finset ℕ)
    (charged : ∀ k < t, (value k).Prime → X < value (k+1) → P (value (k+1)) → value k ∈ exceptions) :
    ((Finset.range (t+1)).filter (fun k => (X < value k ∧ 2 ∣ value k) ∧ P (value k))).card ≤
      X.sqrt.primeCounting + exceptions.card := by
  classical
  let high := (Finset.range (t+1)).filter (fun k => X < value k ∧ 2 ∣ value k)
  let up := (Finset.range t).filter (fun k => value k ≤ X ∧ X < value (k+1))
  let primes := up.filter (fun k => (value k).Prime)
  let comps := up.filter (fun k => ¬(value k).Prime)
  let sel := high.filter (fun k => P (value k))
  let rest := high.filter (fun k => ¬P (value k))
  let paid := primes.filter (fun k => P (value (k+1)))
  let free := primes.filter (fun k => ¬P (value (k+1)))
  have total : sel.card + rest.card = high.card := Finset.card_filter_add_card_filter_not _
  have parts : primes.card + comps.card = up.card := Finset.card_filter_add_card_filter_not _
  have split : paid.card + free.card = primes.card := Finset.card_filter_add_card_filter_not _
  have budget : high.card ≤ up.card := even_count (by omega) evenX missing
  have ordinary : comps.card ≤ X.sqrt.primeCounting := by
    apply composite_crossing_bound
    intro k hk
    obtain ⟨i,n⟩ := Finset.mem_filter.mp hk
    exact ⟨(Finset.mem_filter.mp i).2.1,(Finset.mem_filter.mp i).2.2,n⟩
  have info {k} (hk : k ∈ primes) : k < t ∧ (value k).Prime ∧ X < value (k+1) := by
    obtain ⟨u,prime⟩ := Finset.mem_filter.mp hk
    obtain ⟨time,_,above⟩ := Finset.mem_filter.mp u
    exact ⟨Finset.mem_range.mp time,prime,above⟩
  have pc : paid.card ≤ exceptions.card := by
    apply Finset.card_le_card_of_injOn value
    · intro k hk
      obtain ⟨pr,sel⟩ := Finset.mem_filter.mp hk
      obtain ⟨kt,prime,above⟩ := info pr
      exact charged k kt prime above sel
    · exact fun _ _ _ _ eq => value_injective eq
  have fc : free.card ≤ rest.card := by
    apply Finset.card_le_card_of_injOn (fun k => k+1)
    · intro k hk
      obtain ⟨pr,ns⟩ := Finset.mem_filter.mp hk
      obtain ⟨kt,prime,above⟩ := info pr
      have eq := (prime_crossing_step start prime above).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change k+1 < t+1; omega),
        above,by rw [eq]; omega⟩,ns⟩
    · exact fun _ _ _ _ eq => Nat.succ.inj eq
  have h : sel.card ≤ X.sqrt.primeCounting + exceptions.card := by omega
  simpa only [sel,high,Finset.filter_filter] using h

/-- Before a missing even X ≥ 10, at most π(⌊√X⌋) earlier terms
are multiples of six larger than X. -/
theorem high_sixes_bound {t X : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) :
    ((Finset.range (t+1)).filter (fun k => X < value k ∧ 6 ∣ value k)).card ≤ X.sqrt.primeCounting := by
  have h := selected_evens start evenX missing (fun y => 6 ∣ y) ∅ (by
    intro k _ prime above six
    obtain ⟨big,eq⟩ := prime_crossing_step start prime above
    have nd : ¬3 ∣ value k := fun d => (by omega : 3 ≠ value k)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
    rw [eq] at six
    omega)
  simpa only [Finset.card_empty,Nat.add_zero,show ∀ y : ℕ, ((X < y ∧ 2 ∣ y) ∧ 6 ∣ y) ↔ X < y ∧ 6 ∣ y by
    intro y; omega] using h

end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- A previously observed multiple other than 2s forces all smaller
multiples of 3 preceding 3s to have appeared. Counting its multiples
of six gives a bound uniform in the length of the prefix. -/
theorem seen_factor_bound {t X s y : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (prime : s.Prime) (big : 5 ≤ s)
    (used : y ∈ terms t) (factor : s ∣ y) (different : y ≠ 2*s) :
    s ≤ X/3 + 2*X.sqrt.primeCounting + 2 := by
  classical
  obtain (one | two) | ⟨i,it,yi⟩ := mem_terms.mp used
  · subst y; have := Nat.le_of_dvd (by decide : 0 < 1) factor; omega
  · subst y; have := Nat.le_of_dvd (by decide : 0 < 2) factor; omega
  obtain ⟨m,mi,sec⟩ := previous_second_by prime big (yi ▸ factor) (yi ▸ different)
  have pat := second_prime_pattern m s prime big sec
  let low := Finset.Icc (X/6+1) ((3*s-1)/6)
  let high := (Finset.range (t+1)).filter (fun k => X < value k ∧ 6 ∣ value k)
  have subset : low.image (fun j => 6*j) ⊆ high.image value := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    have seen := pat.2.2.2 (6*j) (by omega) (by omega) (by omega)
    rcases mem_terms.mp seen with (one | two) | ⟨k,km,eq⟩
    · omega
    · omega
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,
        eq ▸ dvd_mul_right 6 j⟩,eq.symm⟩
  have count := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : ℕ => 6*j) from
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h)] at count
  have minCount : (3*s-1)/6-X/6 ≤ high.card := by simpa [low,Nat.card_Icc] using count
  have upper : high.card ≤ X.sqrt.primeCounting := high_sixes_bound start evenX missing
  omega

/-- Every prime value already used while an even X ≥ 10 remains absent
is at most X/3 + 2π(⌊√X⌋) + 2. -/
theorem prime_value_bound {t X s : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (prime : s.Prime) (used : s ∈ terms t) :
    s ≤ X/3 + 2*X.sqrt.primeCounting + 2 := by
  by_cases big : 5 ≤ s
  · exact seen_factor_bound start evenX missing prime big used dvd_rfl (by omega)
  · omega

end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- Count high even terms by charging composite crossings or prime
values in the restricted interval (X/4, X/3 + 2π(⌊√X⌋) + 2]. -/
theorem high_even_interval_bound {t X : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) :
    ((Finset.range (t+1)).filter (fun k => X < value k ∧ 2 ∣ value k)).card ≤
    X.sqrt.primeCounting + ((X/3 + 2*X.sqrt.primeCounting + 2).primeCounting - (X/4).primeCounting) := by
  classical
  let B := X/3 + 2*X.sqrt.primeCounting + 2
  have sub : (X/4).primesLE ⊆ B.primesLE := by
    intro s hs
    obtain ⟨lo,prime⟩ := Nat.mem_primesLE.mp hs
    exact Nat.mem_primesLE.mpr ⟨by dsimp [B]; omega,prime⟩
  have h := selected_evens start evenX missing (fun _ => True) (B.primesLE \ (X/4).primesLE) (by
    intro k kt prime above _
    obtain ⟨_,eq⟩ := prime_crossing_step start prime above
    have bound := prime_value_bound start evenX missing prime (terms_mono kt.le (current_mem k))
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨bound,prime⟩,fun small => by
      have := (Nat.mem_primesLE.mp small).1
      omega⟩)
  simpa only [and_true,Finset.card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,B] using h

/-- At most one high even successor of a prime can carry a prescribed
odd prime q. The other such even terms consume composite crossings. -/
theorem high_even_factor_bound {t X q : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (hq : q.Prime) (odd : q ≠ 2) :
    ((Finset.range (t+1)).filter (fun k => (X < value k ∧ 2 ∣ value k) ∧ q ∣ value k)).card ≤
    X.sqrt.primeCounting + 1 := by
  have h := selected_evens start evenX missing (fun y => q ∣ y) {q} (by
    intro k _ prime above div
    rw [(prime_crossing_step start prime above).2] at div
    have n4 : ¬q ∣ 4 := by
      intro d
      have dt := (hq.dvd_mul.mp (show q ∣ 2*2 from d)).elim id id
      exact odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp dt)
    have eq := (Nat.prime_dvd_prime_iff_eq hq prime).mp ((hq.dvd_mul.mp div).resolve_left n4)
    simpa using eq.symm)
  simpa using h

/-- If every smaller multiple of an odd prime q was used before choosing
y, count the intervening multiples of 2q to bound y in terms of X and q. -/
theorem choice_height_bound {t X q y : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (hq : q.Prime) (odd : q ≠ 2) (pos : 0 < y)
    (used : ∀ z, 0 < z → z < y → q ∣ z → z ∈ terms t) :
    y ≤ X + 2*q*(X.sqrt.primeCounting+2) := by
  classical
  let d := 2*q
  have dp : 0 < d := Nat.mul_pos (by decide) hq.pos
  let low := Finset.Icc (X/d+1) ((y-1)/d)
  let high := (Finset.range (t+1)).filter (fun k => (X < value k ∧ 2 ∣ value k) ∧ q ∣ value k)
  have subset : low.image (fun i => i*d) ⊆ high.image value := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hi
    have big : X < i*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
    have small : i*d ≤ y-1 := (Nat.le_div_iff_mul_le dp).mp hi
    have ev : 2 ∣ i*d := dvd_mul_of_dvd_right (dvd_mul_right 2 q) i
    have fac : q ∣ i*d := dvd_mul_of_dvd_right (dvd_mul_left q 2) i
    rcases mem_terms.mp (used _ (by omega) (by omega) fac) with (one | two) | ⟨k,kt,eq⟩
    · omega
    · omega
    · refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,eq.symm⟩
      rw [← eq]
      exact ⟨⟨big,ev⟩,fac⟩
  have count := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => i*d) from
    fun _ _ h => Nat.mul_right_cancel dp h)] at count
  have lowCount : (y-1)/d-X/d ≤ high.card := by simpa [low,Nat.card_Icc] using count
  have upper : high.card ≤ X.sqrt.primeCounting + 1 := high_even_factor_bound start evenX missing hq odd
  have cap : (y-1)/d+1 ≤ X/d+(X.sqrt.primeCounting+2) := by omega
  have next : y-1 < ((y-1)/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have expand := Nat.mul_le_mul_right d cap
  rw [Nat.add_mul (X/d) (X.sqrt.primeCounting+2) d] at expand
  have rem := Nat.div_mul_le_self X d
  change y ≤ X+d*(X.sqrt.primeCounting+2)
  rw [Nat.mul_comm d]
  omega

/-- Every choice above a still-missing even X is controlled by an odd
prime of bounded size. Its smaller multiples have already appeared and
its distance above X is bounded in terms of the same prime. -/
theorem high_choice {k t X : ℕ} (kt : k ≤ t) (start : 10 ≤ X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (above : X < value (k+1)) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ value (k+1) ∧ q ∣ value k ∧
      q ≤ X/3 + 2*X.sqrt.primeCounting + 2 ∧
      value (k+1) ≤ X + 2*q*(X.sqrt.primeCounting+2) ∧
      ∀ z, 0 < z → z < value (k+1) → q ∣ z → z ∈ terms k := by
  obtain ⟨q,prime,factor,head,⟨w,older,fw⟩,used⟩ := controlling_prime k
  have odd : q ≠ 2 := by
    rintro rfl
    exact missing (terms_mono kt (used X (by omega) above evenX))
  have bound : q ≤ X/3 + 2*X.sqrt.primeCounting + 2 := by
    by_cases big : 5 ≤ q
    · by_cases first : value k = 2*q
      · have different : w ≠ 2*q := fun eq => head_not_older k ((eq.trans first.symm) ▸ older)
        exact seen_factor_bound start evenX missing prime big
          (terms_mono kt (List.mem_of_mem_tail older)) fw different
      · exact seen_factor_bound start evenX missing prime big (terms_mono kt (current_mem k)) head first
    · omega
  have height := choice_height_bound start evenX missing prime odd (show 0 < value (k+1) by omega)
    (fun z pos lt fac => terms_mono kt (used z pos lt fac))
  exact ⟨q,prime,odd,factor,head,bound,height,used⟩

end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- The count of omitted primes below a missing even X gives a necessary
condition on the number of earlier terms larger than X. -/
theorem prefix_deficit {t X : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X) (missing : X ∉ terms t) :
    t+4 + (X.primeCounting - (X/3 + 2*X.sqrt.primeCounting + 2).primeCounting) ≤
      X + ((Finset.range (t+1)).filter (fun k => X < value k)).card := by
  classical
  let B := X/3 + 2*X.sqrt.primeCounting + 2
  let omitted := X.primesLE \ B.primesLE
  let seen := (terms t).toFinset
  let lo := seen.filter (fun n => n < X)
  let hi := seen.filter (fun n => ¬n < X)
  have nd (k : ℕ) : (terms k).Nodup := by
    induction k with
    | zero => decide
    | succ k ih => exact List.nodup_cons.mpr ⟨(step k).1,ih⟩
  have size : seen.card = t+3 := (List.toFinset_card_of_nodup (nd t)).trans (terms_length t)
  have split : lo.card+hi.card=seen.card := Finset.card_filter_add_card_filter_not _
  have nprime : ¬X.Prime := fun p => (by omega : 2 ≠ X) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p).mp evenX)
  have absent {p : ℕ} (hp : p ∈ omitted) : p ∉ seen ∧ p ∈ Finset.Ico 1 X := by
    obtain ⟨isPrime,notB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp isPrime
    refine ⟨fun hs => notB (Nat.mem_primesLE.mpr ⟨prime_value_bound start evenX missing pr
      (List.mem_toFinset.mp hs),pr⟩),Finset.mem_Ico.mpr ⟨pr.pos,lt_of_le_of_ne le ?_⟩⟩
    exact fun eq => nprime (eq ▸ pr)
  have lowPos {n : ℕ} (used : n ∈ terms t) : 0 < n := by
    rcases mem_terms.mp used with (one | two) | ⟨k,_,eq⟩
    · omega
    · omega
    · rw [eq]; exact (value_gt_one k).trans' (by decide)
  have inside : lo ∪ omitted ⊆ Finset.Ico 1 X := by
    intro y hy
    rcases Finset.mem_union.mp hy with l | r
    · obtain ⟨s,lt⟩ := Finset.mem_filter.mp l
      exact Finset.mem_Ico.mpr ⟨lowPos (List.mem_toFinset.mp s),lt⟩
    · exact (absent r).2
  have disjoint : Disjoint lo omitted := Finset.disjoint_left.mpr (fun _ l r =>
    (absent r).1 (Finset.mem_filter.mp l).1)
  have lowCount := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint disjoint,Nat.card_Ico] at lowCount
  have omittedCount : X.primeCounting - B.primeCounting ≤ omitted.card := by
    simpa only [Nat.primesLE_card_eq_primeCounting] using Finset.le_card_sdiff B.primesLE X.primesLE
  let high := (Finset.range (t+1)).filter (fun k => X < value k)
  have sub : hi ⊆ high.image value := by
    intro y hy
    obtain ⟨s,large⟩ := Finset.mem_filter.mp hy
    have used := List.mem_toFinset.mp s
    have ne : y ≠ X := fun eq => missing (eq ▸ used)
    rcases mem_terms.mp used with (one | two) | ⟨k,kt,eq⟩
    · omega
    · omega
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,eq.symm⟩
  have highCount : hi.card ≤ high.card := (Finset.card_le_card sub).trans Finset.card_image_le
  change t+4 + (X.primeCounting - B.primeCounting) ≤ X + high.card
  omega

/-- A fixed even index X ≥ 10 would require enough earlier odd values
above X to make up the missing primes even after all high evens are counted. -/
theorem fixed_even_requires_high_odds {X : ℕ} (start : 10 ≤ X) (evenX : 2 ∣ X) (fixed : a X = X) :
    X.primeCounting - (X/3 + 2*X.sqrt.primeCounting + 2).primeCounting ≤
    ((Finset.range (X-3)).filter (fun k => X < value k ∧ ¬2 ∣ value k)).card +
    X.sqrt.primeCounting + ((X/3 + 2*X.sqrt.primeCounting + 2).primeCounting - (X/4).primeCounting) := by
  let t := X-4
  have idx : t+4=X := by dsimp [t]; omega
  have nextX : value (t+1)=X := by
    rw [← a_add_three]
    simpa only [show t+1+3=X by omega] using fixed
  have missing : X ∉ terms t := nextX ▸ (step t).1
  have lower := prefix_deficit start evenX missing
  have upper := high_even_interval_bound start evenX missing
  let high := (Finset.range (t+1)).filter (fun k => X < value k)
  have split := Finset.card_filter_add_card_filter_not (s := high) (fun k => 2 ∣ value k)
  simp only [high,Finset.filter_filter] at split
  rw [← show t+1=X-3 by omega]
  omega

end ShannonCrossings

open OMA.S_oeis_a384275

theorem OMA.solution : OMA.R_oeis_a384275_R1_H2_R1_H2_R1.H1 := by
  intro p X hp big divides fresh fixed
  have chosen : next (terms (X-4)) = X := by
    change ShannonCrossings.value (X-4+1) = X
    rw [← ShannonCrossings.a_add_three, show X-4+1+3 = X by omega, fixed]
  have dbl := ShannonFixedPoints.first_multiple_is_double hp fresh
    (show p ∣ next (terms (X-4)) by rw [chosen]; exact divides)
  rw [chosen] at dbl
  refine ⟨dbl, ?_, ShannonCrossings.fixed_even_requires_high_odds (by omega)
    (by rw [dbl]; exact dvd_mul_right 2 p) fixed⟩
  by_contra! small
  have := (ShannonPrefix.fixed_through_2400 (by omega) small).mp fixed
  omega
