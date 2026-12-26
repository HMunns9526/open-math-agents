import OMAReductions.R_oeis_a384275_R1_H2_R1_H1_R1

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

namespace ShannonPrefix
open OMA.S_oeis_a384275

private def evenHints : ℕ := 0x1504a7fd3d69f5bf437ed3dea074eda7c53db7d86fba78d3d29e54fca56d3c29d751da5fd3ba9d94eadee1bde9cb4d9a74539a9c34d7a7153829bd4d8a72537699f4d6a6a6f10de34d3a6fd3169a54cea66534299b4c7a65531a9894c2a6053229874b9a6e520e97d4bba60d2ce9754daa64d29e9714b4a5852ba9654afa4dd2969594a8a53528e96b48fa5152da957495a506df0dbf49da4d526292d492a4a525e91347ba48523b6c86d9a45d24690f48ca45521291147fa54d15e90147eda61b4e8f3482a3ed2aa927465a3e51ea8f1473a36d2168c7474a396cd0d9b467a30d16e8e146ea34527a903447a32518a8c1466a28d17e8d3453a2f516a8d545da3bd0e68b1456a295156897450a276c50d8b44fa24d132891442a1f510287b43aa1c51da82b44aa1ad10e853436d761aee863434d721ae685742ea15509a88d441a16d08e851425a0fd08a83d437a04d08284f411a0e506282d413a06d06681f405a0a6ad0d5b407a08503a82540b9fed0c283b3f7a05502280d402a00506a78f404a00cfd67fd3faa4350fe7633f8a1e505e79b3f29f74fda7e33e79f64fab5186a39f4cfbe7c33e8d421a867c73e69f24f8a7bb3e09ef69d0d3b3d79e8cfee77b3dc9f84f9679f3da9eb4f62793432a01ce967a93d29e84f327953db9e0cf3a7973c59e44f1a7893c09e14efe7793b89da4eca7753b59e9ce6676d3b39dcce8e75d3be9dbcea67613ad9d3ceaa7513a69d14e827493a19cdce5673d39a9ce4eae70b3989cb4e534286859c7ce4a72138ed061a0e71338c9c54e0a7113979bace1a6ff38d9b9ce027073799b7cdfa6f99fc33fcdf66ef37a9bc4dda6e53709b76790cf336b9b8cd8e6ab36a9b44d8a6cb35b9b04d9263735e9b34cfe6b3374990cd726b53589b64d866973569a94d3a6a134d9afcc4e6993479a54d2268d34499d4cfa677353998cd0a67b33399c4cdb328665997ccd668132b9994cc265d3289964ca66a32fb9934c9263b3179904c7a65530998fcc56635316987cce65df31498965b0cb73119a0cc0e6452d39884c3a60b32397acc3261595432acbfe6172f1992cbae61194c329cbe66053009834c065ef2fc97d4be25ed2f09774bfa5bb2f3972cbb326864d973cb865d52f2971cb665d12e69714b8324864996dcb925af2de96d6470c8f2d5976cb2e5532dc94acb625ad2d49694b3a5a12c99666410c832c3967cb165952c89614ab65772c095f4af26312e9945caea5712b2c7a18f656f2bd951cac258f2a195a4aae55d2b6953ca765592aa9544a7e58d26d9514a8253d29a94e4a66527296c5e18be51b2b193bca525252a694dca1652128e944c9fe531291941ca2a51128694162b0c57281952c96e50127c93f49ee4f1287932c9da4e526f94248d64e126193ac99e4dd88c311c9a64c726c93561f0c3f25d93349924b326092f49724b525892b49524a324b92bc9364872529286170c2f24591fc93a49526292ac8ee49124692248f64d7219921490247d23991e48ea471844308c8ce46d22f91a48cb06860d913c8c245d22891349a249320b91548964f524f8fcc89244121c90f488642720590d486243721190b485303860790ac82642520e911485e40320c905482240d20290048b639f1fe8fbc7f63e72078f6c7eafd85fb8f8c7ae3e91f28f848423ff1dd8f747b23d51e88f2c80e3931e68f247a63b71e28f0477a3b91df8eac72e3b51d8be617ce3b31d38eb474a3ed1e38dec74239d1d48dfc6c639b20f8c4c7323911f88f0c6ce3951c78e2470a3811be8ddc70636f1bc8dd5e70bcf1b58d7c6e236d1b08da464e2fb1a98d946b638d1b98cfc6b23551a88d3468e31f1ae8b2c68a34119d8cbc66a331196bb6176e32318b8ca464a32119c8cac61e31d18a8ccc5de3111868c25d50bab17f8c2c5ee30117e8be45ea2ed7442e8c5ce2f316b8b945c2e785cf8b6c59e2d972c2e5c5862d51688b35c90b9315b8c144be2c91608b145c629715e8ad455a2bb1538ac45562a51508a7452a33d175891c53228714f8a0c5222b915189dc51a28516e8abc4a628113e89b5bf0b7f13d8a4c4fe26b144888c4ce275137898c4d226112e89644ca1d712888fc4ae24312689544762f114d87bc48a24111eb6616ce233125887c46a231116889c43622f1098885ad0b5b10788e434e21d6ac2d5c406215106884440e1f3104881440227111b870c3fa1f50f887b5a70b4f0f5877c3ca1e10ee874444a1ff0d9876438e1f70ed86fc39a1c90e286f43aa1cb0db87043a619f0dcb3e167e1bb0d786d43621ad6642ccc32e18b0d48694342ca859585fc33a1990c785ec3461870cab26164e1730c886343121810be85d42e2c7858f856c30a16f0cd855c2f216b0f486ac25e16d0b2856429a1450ae854c2ce11b0a084cc29e13709e84d425a14905d84c425615505b848420611d092847c22611908a84442c20af086842420ac08581841c1f611707584041fa0f909f82ac1ea0ef06d831c1ca0e1078833c1d20e306b83741aa14304b83b41be0c30688335770aef06583141820b905882f413e0b305f824c1520a50a883fc0b60ad053826c14209d048823413206f045825411e083044821410207103581dc0c604f03681d3fde0695942b2c0be065030817416a08701581640aa07d03380cc09a047029806c08a04101e814401e03b01a80b55d0abb017808c02e02901080c404e01300e806402aab8557802c02200d0047ffbfe60050007ff3fe9ff15442a8bfcdfdaff67f73fa20250017efbfc1fd6ff580dbf75ff8fc57f8bf8dfd4fe77f23f89fc0fde7ed3fc9fcafcb7ec3f59f9cfc77eabf85faefcd7e93f25f98fca7e43f19f84fbe7e1bf3df52fbc7e03ef5f6efba7dc3ed9fa0f8b7dcbebdfb6f897d93ec1f5cfab7da3dc5f58faa7d43e99f3cfa07d2bec5f2efa47cebe3dfb8fbf7c2be89f26f997f33f05eeef9c7cd3e61f254bc297be35f2cf917c63e1df36f797c53e21f0cf847c0be7dec2f80a5214a5ef6f7e7c13df5ee6f657bd3e39f06f6d7bc3dd9ee949c293bdd5edef727b83db9ed4f687b13e41e7af6c7b4bd8debaf607af3d91ebef557ad3d61eacf547b33c75ea546c28dbd45eaef3b7a83d2de9cf4c7a55170a2ef457a45150a2af3f79cbd09e80f3e79d3ce1e78f377a0bcade6cf34a221445e66f27796bcca85850b790bcc1e5d424284bc6de54f28791bc65e8cf35789bc91e40f2678fbd25de6f1e78d3c89e5ef0178c3c59e28f05787bc49e20f0e7865030a06f097833c11e04f0077f4ff09feefd78abbfddd2f0a77abbf1df13f427ebbdddd6f1176bbbd1de4ef077b3beddc2eee773bbb1dd4ee677d3acddd0ee576fbbc5d9eee076f3b69da8edc76cbb2dda4ed6766bb89dbaec975fbb39d90eca763bc0dd12ec67613b027584eb760baedd88ebd753bb4dd4aebc7843b8dd32ebe756bae9d6ceb875abaaddb0ec574fbac9d5eea97683a05d60eae9c21385d46eac7553aa1d42ea67513a81d3ce9c74bba69d30e967483a51d16e8e7463a29d24e8d741ba21d22e7b7433a09d3ae637404d509aae7f742b9ddcfce7a73c39f1ce6e7699e133dcdae79737b9d1ce4e6e99a1335ccee70734ba4dc82e6a7343989cc8e6172f3981ccae3972d39626384c772ab96dca2e4772b39b1cbee457293941c9d304260b90dc98e4a7243951c9ae3f7233909c7ce66729b8b5c80e3d71d4bd097ae3771a38c5c92e1b71938c1c70e33714b8b9c46e4f702b8a9c6ce03712b8a1c4ce20712387dc32e2b708b879c88df170e3861c2d2c4258b84dc1ae226efb851c24e1a70ab82dc20e0e7063829c10e067013811c0edf96f5b801bfce016fbb7f1bf52a4254b7edbeadef6fc37d9be8df06f74a30946de96f93785bd8dea6f43791bc4de66f1b765bbcde06eeb769bb127424eb75dba2dcb6eb37b5b5edce6e9383db32dd46e7b705b90dc66e536edb62dc56dfb709b7d24c249b6e5b78dba6dc36c9b5cdd06e1b6a5b6cdb36d6b69db80db56cfb6a9b4d22c245b685b36da46d036b1b4ad976cf3671b34db06b3b659b44d936cc3655b1ed926c83639b14d886c34810902d836c635edadad896bfb6123f847f6beb5ddae2d806bc35d9b50d916b1b5e9b3ad4b6ba35c9afcd736aeb651a8ad706b5b5b9ad4d666b0b55daead5b6b43595ac4d606af3569b04d6f6a4b571ab2d5f6a8b561a9cd4c6a33559aa6d4d6a0b511a84d406a5350da72d3e8d211a5a76d47698b4f1a74d50684b4e1a6cd3069934bda6ad1969746308c6d29691b475a58d286953495a90d3768ab499a48d2268f45d08bad17690346da68d0d68d3461a2cd126a934cd9ead14688b42da0ad0e686342a2a845567fb421a0cd04693b375a04d0067f34419aecfd677b3e99f8cf9679b3e19e513c227b3b59e0d07666b3a99cece167433999dcce966fb3919c1124224b36d9b0cde650b3599a5114222b33d9aaccb660b3699a6cc567b329d9a0cce886110d992cc366cb2fd998cca66443f087ecbd6633311984ce2668b2bd980cbe65e32e9970cb665932d1962cb7654b26d960caa65332b9956ca564fb2a1946cad64bb289940c9e64e3269924c8e6443259926c99647b215914c8d63fb21a16842d643b205908c8264031f98f509c213b1d58f6c67638b22d8cac78638425084ac6f64831358f8c6b646310d8dcc6a63431c986ec6c634b18d928c7d627b1998c8c626303179930c7961db1698aec5d629b1618ad06c20db1458a8c52628317188ec4e8321065896c456243119888c4262030f9870c3a61ab1d98b2c1f61e30e5866c3661930ad8aac2962530f5846c3061740f081ec2d613b0fd832c2c8121025836c2a6143099844c2060d407080ec15610b1257fec2460eb00581ec1e609b0d17dac1860e305d81ac126083039814c0c604b019804ff41feafdd800fec1fdafc5806bf95ff2ff17f0bf660b30157c6bf46042f9d7e4bf05f62fb97d6be85f32fa97debd55f13f507eabdf5ecaf957b6be05f9af157b8fc41f8af4d7f4bb15ed2f617a4bd65e8aff577ebde5ebaf257a0bce5e62f19794bc75e0af11780bbe5e6ae9d774bc25deaecd770bb67ca0f9575ebb25da2eb5776ba15d72ea5746bac5d52ea1744f7c1efae75740b9e5d22e5573eb7d5d82e9571eb9a5cb2e49730b915daadad720b945c3af21756b715c72e996beb885c5ae056eeb867ae0f5d70ab825bfade572eb695c02df9714b835baadf16f4b785bb2dc9708b415b63d107a2b735b3ada96d0b665b22dc1666b627960f2d6c2b5b5b6ad4d6c0f1c1e3ad556bcb5a5b72d356b0b565aa2d3d6b2b4b5a92d4169cb4c5a4ad0d68cb445a12d2968ab3b5a02cf9674b385992cc1668b3d597acd96c6af95972cc564eb1d5962ca9dc83b9595ac9563eb3958baca164cb245a42cd561eb225902c79638b187660ecd632b0d59babf5634b21585ac59624b0e584abfd626af75863ad075ab07580ac29610ea41d4abed620ad55822c09600afc57d2be15ecb06569abd55deaf25772bb15d0afe55dab915e0ae1575ac1558eae6574ab6d5c4e841d0ab8d5baae056f2b715b0ada56bab495a0aea56fab255a8acb5672b2958cacd561ab215a2ab7562397072eac555fab09580abe55e2ae956cab355caabd54aab456b2a35564e3c1c7aab554eab05572ae1562aa35552a75550aa67160e2d542aa45512a8153ca9c54d2a6152aa9b548aa59520a8e5492a25518a885432a0d51ea6d53f2a0950ea7954029f54f4a7653a29c54d6a5d53929c14f0a73534a9b94d8a7c51fa9a9514a4353437706eea6553ba945456a6452fa9894c0a5e6e60dcd4b2a5c52d2961b88371529a9354aca52533296d48aa5052736d06daa47525292148ca415222909480a3c51ba8b54aaa2751f28ed46aa3851b28c145ca3a519a89549ea1551928bd452a23525a835458a2a6be0d7d43aa175132889ad835b508a881ac8359505a86942ca12508282543ca19501a8913d2a14507a8a1436a01507282940ca08502a7ed3e2a004ff35506aa9ff4fca7f13f49f450c281d3ca9f64f9a80938a9ee4fc275d3829ed4f826ed3d49e84f327b13ba9d34f3a7853b69e44f0347068e9d54ef27593e49af4ea27493a09ce4ec27453be9b94e627293909c64e1a6f53929bf4e227093b49cd4d9a70137ccf419ea6dd3749b84db26f134e9b54f1272d33a9b44d933b06769b14e7a6453609aa66e0cdd34a9a866a0cd533e9a24d3265d3569954d0267935c9734ce26693309964cca62d2fa9924c6a61d32098e4c6261931497f4d0a59d3089826560cad3029934b6a6013109834bca5f92f4ca4194a5ed2ea9784bb25d12e096e4b925bd2c29684b625a52c69664b125a92ca95b4b025798e831d4aba5692ac9524a825512a294b4a7252928c9484a9a4dd28a93f4aea4ed23294c4a3a4f52849406260c4d27293c49d24e126893249b24cd242930494a47d25c9584a0a44d25492849324f9262917492248123c91848b248921a91448d242d202915493a4452388e7489305060a90f496a3cd22090a484243121291b468a4391f6906481301060290347ea4011fc8fc47d23e11e88f147ba3b51e48f05f20be51d68ee47523a11cc8e247023791b48d85ea0bd51be8d346ca38d1928d646923711fe8a14682ef05de8cd472a2dd19c8c8463235119e8c5465230518e8d5459a3111728ab46022f97382e745aa2bd1788ba47b235d1328b85c60b8d1528bb458a2d91608ae45522a11488b243ea2991468a044f22711348c2443a2b114e89344ea23d1028965ba0b7512e88b44a2249120b5c16ba21511c88a45122550f6888443221113088d43ba20912286f44021f90f087c43ca1fd11286343b21c90dc87a43aa1ad0e0873432a1b16782cf436a19d0d486843321910c085a42f21550b0b14162a13d0c284742a21710ae84d429214109c84c4252121088846421a12507684242b212d06a84041ea16d03a83c57a0af506e83a41c20d906483041f20e505e834418a0ad05c862422a02d050826411207d04a81b41020795982b340ca0350388184169ffd02c81240d20250287e5408203901080c408a00d0148074099fe500c82a40b9fc50088005560aad0027fb3ff1ff0ff48023fe9fccff07f63f91fc15282a53f79fd4fce7d93f71fa4fd87ea3f41f98fc4a841509f8cfba7d73f01f90fbe7d53ed1f60fac7d43e81f78f527ce3e51f20f967c13db9f194a82953df9f08f807be3e91f1cf627bc3dd29305267b93d99f44f2e7b43d91f10f7a7af3db1e1cf607ae3d528d051a7a73d69e64f507a63d11e90f367c53d59e44f3ca1c1439e54f427933cd28305067893cc1e58f287903c71ee0f4a77f3c91e04f467753c61e28f10a041409e0cefa7863c21e80ec67823bf1de0f0077b3c29dbcef47773ba1dc8eec7673b89dacedc76a3b41d993b82773b29d7cf1e7393b21d78ee07693ad9d88eba76c3999d64eb875a3ac1d58ea47543a69d28e909ac1359d04ea674939f9cc4e8c7603929d10e847404d209a4e7673e39d1cd4ea07433969ce0e6c9941329cbce6472e3951ca0e9c73d38d9cb0e5274738c9cc0e5672139325f04be71d3901c78e3071638d1c44e287223809c5ce1a71238825904b270b3919c54e0e70e38525704ae70537f9c20e0671c3879bd4e0470037f1bf0df06f637c9bbcdca6f44a20944de66ed3739be8d966f037724b04966e13751b98de46eb36e9b90dc46e036f1b68da86d836d9b44d8e6d63679b48da06ce3831ba4d5e6cc3649b54d7e6ca3641ba0dae6b536324104826c335b9af4d848ec11d9ac4d806be3861b8cd226ba35b1ac8d606b83599aa4d686a73609a6cd5c6ac35523904726ab3529aa0d486a234e233046669934f9a54d1669a34c1a58d2469e34b9a24d2068e35019acd1468645a08b4d0e6933389a08d0868d3399a00cfc67b33a99bcd0267733e19e8d4c68f33099e0cec67434419f4cce67233819b911822333499b0cd4668336997cccc66032e998ccb265e33118dccb887410e995ccb465832b1950ca46503261938c9665132198d4c946463241914c7663132018f8c8463f31c98b4c9e62931e18e8c7063231298c0c5c62c31518a0c4c624416082cc4262730c9880c4461d30998d8c0261e3199814c3861a4120824c366153079860c2c5ed3091840c1c5ff2fa9824c1860a3041818c046002ff182cbd25fa2fc1fd03fa5f72fe97bcbec5f22fa17c4c065dd2f817acc085f92f197b8bd45e82f09798bc87dc0fb9794bbe5e22ef1f303e65d92ee1768bb05d62e71780b625d02e3974cb8a5cc2e9175cb7a5ca2e31710b845c03d607acb825bb2e6970cb725be2dd1e703ce5b52dc16d8b685b02d716c8b5e5a92db9684b585aa2d41698b485c82ac968cb4059e3be077cb3a5972cd1660b205a22c6966cb4a5832ca1644b0e57d2c61628b1c58b2c29620b0c5802ba9658b1256f2be15e8e981d32bc95ccafe5712b195e0e781cf2b695d8ae47340e6959cb045532b815b8ad255f2b515a0acc5922bd9534ac85623920724ab655e2ae1568aac56029a9550afc56b2a29560aaa54f2a91528a9856129f9540a965412a31508e081c12a19524a6653e2a7151ca7254029e94dca786ec0dd94c4a5653a29c14d8db81b729294d0a6054829d9484a5c52a29314c8a5a5232941474a4852228c9478d881b12899470a345182891af035e50d2881438a404f728b143ca0a514276941ca3e4f92861420a0c50228014289be4fc28214049e64e527d13f89f64f527c13d8d281a527793c89e04ee2741a303464e927193b09ce4e226e93809bc4d6273136c9e24c326d135c9a24d426913609a64c925d93409946640cc932c98a4ea26c92dc9904c6262133894a4c226012f89784b825b12d09646440c892cc95a4bf25a92ac9604ae25618d031a4a725512a094c4a225d12bc9324a425c91ec94049e24d928492e48d24e125893049124f9214924490247185030a48f244923091448824312548e648424112008fc479237920c8ea47c2fe05fc8fa47723d11d893448723091d08e44702f605ec8e246b23711a88d046623c11b48ae462232916c8c045e2ea05d48be45922991708b4458229112c8ce43922816f02de44d22b10c489c44c2239128890446220114486e44421d90f887444221e90cc87044121590d8b3816721a90bc86443021710b08544262c2058484642920f90908445740ae905c840428210904c83441820b105082456c0ad904483a40320810388163f920290308144151f790088004062008fdc7fc41e2068fac7f83fa1fc0fd8a881511f990207ba3f41f90fc07dc3ea1f38fb47c63d91f40f987c83e2296052c7c23ff1e08f807b43d61ee0fa47a63de1ea8f6c79a3bf1ea0f3c7a43d01e70f207983c91e18f6075e3c61df0f2878a3bb1e00ef47743b827a04f476e3b11db13902723ab1da0ec87604dc09b8e9473e3ae1d50f0876a39b1d40e9875839d1d10e8073c39a26604cc7323931cc0e4872c3851d38e447383951d18df472038d1c50e2070438e1c48dfc7083871bc8e0070c3651bd8df86ec37a1ba8e046ce37424a04946de3721b58d846e036e1b60da46f03531b50da06c43641c18d246cc3631ae8d806bc3581ae0d5c6b434f1ab11b02363511aa0d408c81191a58d1469c34a1a90d346863481a3115022a33f1a10d0067c33c19d0ce066c43c0878cb467232f19a0cc886810d1938ccc68231f1980cb062e3251950ca06443241908c6c6403441988c2c63c31a1970c8c61a31820e041c62a3121878c2462030e18b0c4460e32618c8bfc61830a1840c188081011818c005fc2fa17e8bcc5d22f817b0fb01f62f117b8b846042fb1768bd05e42f01750b985dc2eb1728b885d02c91700b785b82d916f8b445862d81e203c45a62d616d0b545c82bf1690ef01de2cd1638b4059c2ec16d8ae45942c81630b105842c01658ac457c3a40748aec5822b71568af05742b615c0a6c5642b01ca039455e2b51538ab87180e31548ab05502a31530a905442a014c8a3c53c37c06f8a7453429814b0a485202aa14f8a245282911458a3851428814b89d450c28414109fc50a27b1388a004fc27c13d09e04e434c06989e44e626d13b09bc4fa26313809b84d0266135099c4c225b13209884d824d1300c7018e25512f09684ac314062893c4b025d12389484a024e12488d44a62451260928490304060890c48c24217e02fc47a24011f08e046c232122089c47423711488c0454234118889445623f10888a047822f10a88885a80b510f88b841e22010f089844221710e08684302cc0598864426216109083842821b102884041a2030fc88205680ad10388044082021000a7014e1f510507b43fc1fa10307fc3e21f80fb07d03e01f20f787ec3c21ee146028c3d21ec0f407983c41de0f507943b61e00ee878c3aa1dc0ed07604e809d0eb872c3a21d612e025c38a1d40e907403c81d90e187383941c612a025437e1c80da873038e1bd0e1070037c1ba0dc06f03721ab0ce86c836c1b30d486b83601a70d506a034c22c045868435a1970d1089011219b0d2067c33419e0c3866032c1920ca862c32018e106020c3121830c606283101a00c985e430c1820c005f83f807f0be863c2d217c0bb86042e617a0bc05d82e01740b885ac2dc16c0b505c82da1630b405982c415f0b2855c29215e0a785642b815a0ac07100e21530a685582a41b4036851c2a014e0a405182881600aa84fc294145095850835806b0a084ec28019c03384d427c13a0ca019425e12909c04d82621270aa050c24213209804b830806109184b025412809a04b423e126091047824011d08b84682301160b20164216114089044020c10e084844c1fa108082844420610a07b84101fe10208003f829805307c83cc1f80f809e013c1da0f607903e81ea0eb07803a01cc0ee06e83a81ce0d107203881bc124024836c1c20d706683701b411c023835419e0d806b03801b20cb069034019c0ca086010c1920cc05d83181880c206402e417c0c005e82e81700f401e82dc1860a905b02d01640b007600ec1620ab05702981540af05082a014a0a204f035006a09f04c824c138098050026c12209604902f005e08d043824011c0ac0158204114088043026811e079042020011808503b81f80f40a401481ec0ea08203e81cc0f007604a00940de07203801b80d806a033018c0d205f02a81900d005b03101f003e05d03001780e801d02b81440b405602c01340a8052028012c09c04a024017002e045021010007c04602080dc07803a026004c07203f01880e008801101980d806402d01800b806800d01380a804c02c0058084036024011008005002300c807803401800b007000e015009004001c014002803c0120030060028010006
private def hintAt (n : ℕ) := (evenHints >>> (13*(n-4))) % 8192

private def evenVerify (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | count+1, n, h, free, older =>
    let shared := headMask cap h
    let candidates := free &&& older &&& shared
    let v := hintAt n
    decide (0 < v ∧ v ≤ cap) &&
      decide (candidates % (single (v+1)) = single v) &&
      decide (2 ∣ n → n ≤ cap ∧ free.testBit n = false) &&
      evenVerify cap count (n+1) v (free ^^^ (single v)) (older ||| shared)

private theorem evenVerify_sound {cap count k h free older : ℕ}
    (head : (terms k).headD 0 = h) (positive : 0 < h)
    (fresh : ∀ i ≤ cap, free.testBit i = true ↔ 0 < i ∧ i ∉ terms k)
    (old : ∀ i ≤ cap, older.testBit i = true ↔ ∃ x ∈ (terms k).tail, 1 < i.gcd x)
    (checked : evenVerify cap count (k+4) h free older = true) :
    ∀ n, k+4 ≤ n → n < k+4+count → 2 ∣ n → n ∈ terms (n-4) := by
  induction count generalizing k h free older with
  | zero => omega
  | succ count ih =>
    let shared := headMask cap h
    let z := free &&& older &&& shared
    let v := hintAt (k+4)
    change (((decide (0 < v ∧ v ≤ cap) && decide (z % single (v+1) = single v)) &&
      decide (2 ∣ k+4 → k+4 ≤ cap ∧ free.testBit (k+4) = false)) &&
      evenVerify cap count (k+4+1) v (free ^^^ single v) (older ||| shared)) = true at checked
    simp only [Bool.and_eq_true,decide_eq_true_eq,single_eq] at checked
    obtain ⟨⟨⟨⟨hv,hcap⟩,bits⟩,fixed⟩,rest⟩ := checked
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
    intro n hn upper
    rcases eq_or_lt_of_le hn with eq | lt
    · subst n
      intro even
      obtain ⟨bound,off⟩ := fixed even
      rw [Nat.add_sub_cancel]
      by_contra miss
      have bit := (fresh (k+4) bound).2 ⟨by omega,miss⟩
      simp [bit] at off
    · exact later n (by omega) (by omega)

def evenCheck (cap count : ℕ) := evenVerify cap count 4 4 (unusedSeed cap) (headMask cap 2)

theorem certified_even {cap count : ℕ} (checked : evenCheck cap count = true)
    {n : ℕ} (hn : 4 ≤ n) (bound : n ≤ count+3) :
    2 ∣ n → n ∈ terms (n-4) := by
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
  have outcome := evenVerify_sound (k := 0) rfl (by decide : 0 < 4) seedFree seedOld checked
  exact outcome n (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem checkedEvens : evenCheck 7156 4997 = true := by decide +kernel

theorem even_through_5000 {n : ℕ} (hn : 4 ≤ n) (le : n ≤ 5000) (even : 2 ∣ n) :
    n ∈ terms (n-4) := certified_even checkedEvens hn le even
end ShannonPrefix

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- The threshold is chosen so that when a selected value has a controller
above it, no other prime above the threshold can divide that value. -/
private def cutoff (X : ℕ) := X.sqrt + 2*(X.sqrt.primeCounting+2)
private def chargeCap (X : ℕ) :=
  1 + Nat.log 5 (X/6 + (X.sqrt.primeCounting+2))

private def eligibleFactors (X h : ℕ) := h.primeFactors.filter (fun q =>
  q ≠ 2 ∧ h ≤ X + 2*q*(X.sqrt.primeCounting+2))
private def plain (h : ℕ) : Prop := ¬ ∃ s : ℕ, s.Prime ∧ h = 4*s

private theorem boundsAt {X : ℕ} (start : 2400 < X) :
    4*cutoff X ≤ X ∧ X/3 + 2*X.sqrt.primeCounting + 2 < X := by
  have sq := Nat.sqrt_le X
  have pi := pi_half X.sqrt
  have hs : 8*X.sqrt+24 ≤ X := by
    by_cases h : X.sqrt ≤ 16
    · omega
    · nlinarith
  unfold cutoff
  omega

private theorem unique_big {X r q y : ℕ} (rp : r.Prime) (qp : q.Prime)
    (rb : cutoff X < r) (qb : cutoff X < q)
    (ry : r ∣ y) (qy : q ∣ y) (pos : 0 < y)
    (height : y ≤ X + 2*r*(X.sqrt.primeCounting+2)) : r=q := by
  by_contra diff
  have dvd := ((Nat.coprime_primes rp qp).mpr diff).mul_dvd_of_dvd_of_dvd ry qy
  have le := Nat.le_of_dvd pos dvd
  have sr : X.sqrt+1 ≤ r := by unfold cutoff at rb; omega
  have large : X.sqrt+1+2*(X.sqrt.primeCounting+2) ≤ q := by unfold cutoff at qb; omega
  have mul := Nat.mul_le_mul_left r large
  have sq := Nat.lt_succ_sqrt X
  have sub := Nat.mul_le_mul_right (X.sqrt+1) sr
  nlinarith

private theorem exceptional_factor {q h : ℕ} (qp : q.Prime) (odd : q ≠ 2)
    (div : q ∣ h) (exc : ¬ plain h) : h = 4*q := by
  classical
  obtain ⟨s,sp,eq⟩ := not_not.mp exc
  rw [eq] at div
  rcases qp.dvd_mul.mp div with d | d
  · have two := (qp.dvd_mul.mp (show q ∣ 2*2 from d)).elim id id
    exact False.elim (odd ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp two))
  · rw [(Nat.prime_dvd_prime_iff_eq qp sp).mp d,eq]

private theorem three_then_prime {k q : ℕ} (qp : q.Prime) (big : 5 ≤ q)
    (head : value k = 3*q) : value (k+1) = q := by
  obtain ⟨m,_,s⟩ := previous_second_by (i:=k) qp big (by rw [head]; exact dvd_mul_left q 3) (by omega)
  have pat := second_prime_pattern m q qp big s
  have eq := value_injective (head.trans pat.1.symm)
  rw [eq]
  exact pat.2.1

/-- If q is the smallest eligible odd prime, all the other eligible
factors are at least 5. Their product times 2q divides h. The height
estimate for q itself bounds the product by X/6 + π(√X) + 2. -/
private theorem factor_budget {h X : ℕ} (hp : 0 < h) (ev : 2 ∣ h) :
    (eligibleFactors X h).card ≤ chargeCap X := by
  let F := eligibleFactors X h
  by_cases empty : F.Nonempty
  · let q := F.min' empty
    have mem : q ∈ F := Finset.min'_mem F empty
    obtain ⟨fq,ne,height⟩ := Finset.mem_filter.mp mem
    have qp := Nat.prime_of_mem_primeFactors fq
    have q3 : 3 ≤ q := by have := qp.two_le; omega
    let R := F.erase q
    have fac : 5^R.card ≤ ∏ i ∈ R, i := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod' 
      intro i hi
      obtain ⟨diff,fi⟩ := Finset.mem_erase.mp hi
      have low : q ≤ i := Finset.min'_le F i fi
      obtain ⟨pi,ine,_⟩ := Finset.mem_filter.mp fi
      have odd := (Nat.prime_of_mem_primeFactors pi).eq_two_or_odd.resolve_left ine
      omega
    have sub : insert 2 F ⊆ h.primeFactors := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | mem'
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ev, hp.ne'⟩
      · exact (Finset.mem_filter.mp mem').1
    have cmp : (∏ i ∈ insert 2 F, i) ≤ h :=
      (Finset.prod_le_prod_of_subset_of_one_le' sub (fun i hi _ =>
        (Nat.prime_of_mem_primeFactors hi).one_lt.le)).trans
          (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd h))
    have no2 : 2 ∉ F := fun h2 => (Finset.mem_filter.mp h2).2.1 rfl
    rw [Finset.prod_insert no2,← Finset.mul_prod_erase F (fun i => i) mem] at cmp
    have product : 2*q*5^R.card ≤ h := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q fac)).trans cmp
    have limit : 5^R.card ≤ X/6 + (X.sqrt.primeCounting+2) := by
      by_contra! bad
      have step := Nat.mul_le_mul_left (2*q)
        (show X/6+1+(X.sqrt.primeCounting+2) ≤ 5^R.card by omega)
      have low := Nat.mul_le_mul_right (X/6+1) (show 6 ≤ 2*q by omega)
      rw [Nat.mul_add] at step
      omega
    have log := Nat.le_log_of_pow_le (by decide : 1 < 5) limit
    have size : R.card = F.card-1 := Finset.card_erase_of_mem mem
    change F.card ≤ _
    unfold chargeCap
    omega
  · change F.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]
    omega

private theorem first_above {X y q : ℕ} (qp : q.Prime) (div : q ∣ y)
    (hi : X < y) (near : y-q ≤ X) : (X/q+1)*q = y := by
  obtain ⟨n,hn⟩ := div
  rw [Nat.mul_comm] at hn
  have a : X/q < n := (Nat.div_lt_iff_lt_mul qp.pos).mpr (by omega)
  have b : n-1 ≤ X/q := (Nat.le_div_iff_mul_le qp.pos).mpr (by rw [Nat.sub_mul,one_mul]; omega)
  rw [show X/q+1=n by omega,hn]

private noncomputable def pool (X t : ℕ) : Finset ℕ := by
  classical
  exact ((cutoff X).primesLE.image (fun q => (X/q+1)*q)) ∪
    (((Finset.range (t+1)).filter (fun k => (X < value k ∧ 2 ∣ value k) ∧ plain (value k))).biUnion
      (fun k => (eligibleFactors X (value k)).image (fun q => value k + q)))

private theorem pool_card {X t : ℕ} (start : 2400 < X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) :
    (pool X t).card ≤ (cutoff X).primeCounting + X.sqrt.primeCounting * chargeCap X := by
  classical
  have small := selected_evens (X:=X) (t:=t) (by omega) evenX missing plain ∅ (by
    intro k _ prime above sel
    exact False.elim (sel ⟨value k,prime,(prime_crossing_step (by omega) prime above).2⟩))
  rw [Finset.card_empty,Nat.add_zero] at small
  unfold pool
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add (Finset.card_image_le.trans (le_of_eq (Nat.primesLE_card_eq_primeCounting _))) ?_
  apply le_trans _ (Nat.mul_le_mul_right _ small)
  apply Finset.card_biUnion_le_card_mul
  intro k hk
  obtain ⟨_,⟨hi,ev⟩,_⟩ := Finset.mem_filter.mp hk
  exact Finset.card_image_le.trans (factor_budget (by omega) ev)

/-- Every odd choice not charged to the pool has a large controller.
The preceding multiple is either low or exactly four times that prime. -/
private theorem outside {X t k q : ℕ} (start : 2400 < X) (kt : k ≤ t)
    (hi : X < value (k+1)) (odd : ¬2 ∣ value (k+1))
    (out : value (k+1) ∉ pool X t)
    (qp : q.Prime) (ne : q ≠ 2) (div : q ∣ value (k+1))
    (height : value (k+1) ≤ X + 2*q*(X.sqrt.primeCounting+2))
    (used : ∀ z, 0 < z → z < value (k+1) → q ∣ z → z ∈ terms k) :
    cutoff X < q ∧ (value (k+1)-q ≤ X ∨ value (k+1) = 5*q) := by
  classical
  obtain ⟨sm,lt⟩ := boundsAt start
  have pos := qp.pos
  have parity := qp.eq_two_or_odd.resolve_left ne
  by_cases near : value (k+1)-q ≤ X
  · refine ⟨lt_of_not_ge (fun low => out ?_),Or.inl near⟩
    unfold pool
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨q,Nat.mem_primesLE.mpr ⟨low,qp⟩,first_above qp div hi near⟩)
  have fac := Nat.dvd_sub div (dvd_refl q)
  have appeared := used _ (by omega) (by omega) fac
  have exc : ¬plain (value (k+1)-q) := by
    intro ok
    rcases mem_terms.mp appeared with (one | two) | ⟨j,jk,eq⟩
    · omega
    · omega
    · apply out
      unfold pool
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),⟨by omega,by omega⟩,eq ▸ ok⟩,?_⟩
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,eq ▸ fac,by omega⟩,ne,by omega⟩,by omega⟩
  have := exceptional_factor qp ne fac exc
  omega

/-- Two successive high odd values outside the pool are impossible.
Their large controlling primes would coincide. Then the second value
is 5q, forcing the first to be 3q, whose successor must instead be q. -/
private theorem no_pair {X t k : ℕ} (start : 2400 < X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) (kt : k+1 ≤ t)
    (hi : X < value (k+1)) (odd : ¬2 ∣ value (k+1)) (out : value (k+1) ∉ pool X t)
    (hi' : X < value (k+1+1)) (odd' : ¬2 ∣ value (k+1+1)) (out' : value (k+1+1) ∉ pool X t) :
    False := by
  obtain ⟨r,rp,rne,rd,_,rb,rh,ru⟩ :=
    high_choice (k:=k) (by omega) (by omega) evenX missing hi
  obtain ⟨q,qp,qne,qd,qw,qb,qh,qu⟩ :=
    high_choice kt (by omega) evenX missing hi'
  have large := (outside start (by omega : k ≤ t) hi odd out rp rne rd rh ru).1
  obtain ⟨big,caseY⟩ := outside start kt hi' odd' out' qp qne qd qh qu
  have eq := unique_big rp qp large big rd qw (by omega) rh
  subst r
  have strict : value (k+1) < value (k+1+1) := by
    rcases lt_trichotomy (value (k+1)) (value (k+1+1)) with lt | e | gt
    · exact lt
    · have := value_injective e; omega
    · exact False.elim ((step (k+1)).1 (terms_mono (Nat.le_succ k) (ru (value (k+1+1)) (by omega) gt qd)))
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt strict) (Nat.dvd_sub qd qw)
  have qsmall := (boundsAt start).2
  have five : value (k+1+1) = 5*q := by omega
  have three : value (k+1) = 3*q := by
    obtain ⟨d,hd⟩ := qw
    have l : 1 < d := Nat.lt_of_mul_lt_mul_left
      (show q*1 < q*d by rw [mul_one,← hd]; omega)
    have u : d ≤ 4 := Nat.le_of_mul_le_mul_left
      (show q*d ≤ q*4 by rw [← hd,Nat.mul_comm q 4]; omega) qp.pos
    interval_cases d <;> simp only [Nat.mul_comm q] at hd <;> omega
  have q5 : 5 ≤ q := by unfold cutoff at big; omega
  have := three_then_prime qp q5 three
  omega

/-- Inject the indices not counted in the pool into the union of
composite upcrossings and high odd indices counted in the pool. -/
theorem odd_bound {X t : ℕ} (start : 2400 < X) (evenX : 2 ∣ X)
    (missing : X ∉ terms t) :
    ((Finset.range (t+1)).filter (fun k => X < value k ∧ ¬2 ∣ value k)).card ≤
      2*((cutoff X).primeCounting + X.sqrt.primeCounting * chargeCap X) +
      X.sqrt.primeCounting := by
  classical
  let odds := (Finset.range (t+1)).filter (fun k => X < value k ∧ ¬2 ∣ value k)
  let inside := odds.filter (fun k => value k ∈ pool X t)
  let rest := odds.filter (fun k => value k ∉ pool X t)
  let up := (Finset.range t).filter (fun k => value k ≤ X ∧ X < value (k+1) ∧ ¬(value k).Prime)
  have split : inside.card + rest.card = odds.card := Finset.card_filter_add_card_filter_not _
  have first : inside.card ≤ (pool X t).card := by
    apply Finset.card_le_card_of_injOn value
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · exact fun _ _ _ _ eq => value_injective eq
  have upper := pool_card start evenX missing
  have budget : up.card ≤ X.sqrt.primeCounting :=
    composite_crossing_bound X up (fun _ h => (Finset.mem_filter.mp h).2)
  have nz {k : ℕ} (mem : k ∈ rest) : 0 < k := by
    have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.1
    by_contra! le
    rw [show k = 0 by omega,value_zero] at hi
    omega
  have charge : rest.card ≤ (up ∪ inside).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i-1)
    · intro i mem
      cases i with
      | zero => exact False.elim (Nat.lt_irrefl 0 (nz mem))
      | succ k =>
        change k ∈ up ∪ inside
        obtain ⟨member,out⟩ := Finset.mem_filter.mp mem
        obtain ⟨idx,hi,odd⟩ := Finset.mem_filter.mp member
        have kt := Finset.mem_range.mp idx
        by_cases low : value k ≤ X
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),low,hi,?_⟩
          intro prime
          have := (prime_crossing_step (by omega) prime hi).2
          omega
        have oddPrev : ¬2 ∣ value k := fun ev => (not_lt_of_ge (high_even_returns
          (by omega : 0 < X) evenX (fun h => missing (terms_mono (by omega : k ≤ t) h)) ev)) hi
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),by omega,oddPrev⟩,?_⟩
        by_contra prev
        cases k with
        | zero => rw [value_zero] at low; omega
        | succ j => exact no_pair start evenX missing (by omega : j+1 ≤ t) (lt_of_not_ge low) oddPrev prev hi odd out
    · intro i hi j hj eq
      have := nz hi
      have := nz hj
      dsimp at eq
      omega
  have u := Finset.card_union_le up inside
  change odds.card ≤ _
  omega


/-- A purely numerical test, with no reference to the sequence, suffices
to show that an even value has already appeared before its own index. -/
theorem early_of_surplus {X : ℕ} (start : 2400 < X) (evenX : 2 ∣ X)
    (surplus :
      2*((cutoff X).primeCounting + X.sqrt.primeCounting * chargeCap X) +
      2*X.sqrt.primeCounting +
      ((X/3 + 2*X.sqrt.primeCounting + 2).primeCounting - (X/4).primeCounting) <
      X.primeCounting - (X/3 + 2*X.sqrt.primeCounting + 2).primeCounting) :
    X ∈ terms (X-4) := by
  by_contra missing
  have low := prefix_deficit (by omega) evenX missing
  have ev := high_even_interval_bound (by omega) evenX missing
  have od := odd_bound start evenX missing
  let high := (Finset.range (X-4+1)).filter (fun k => X < value k)
  have split := Finset.card_filter_add_card_filter_not (s := high) (fun k => 2 ∣ value k)
  simp only [high,Finset.filter_filter] at split
  omega

end ShannonCrossings
namespace ShannonCrossings
open OMA.S_oeis_a384275

private def testPrime (i : ℕ) : Bool :=
  if i ≤ 128 then decide i.Prime else decide (i.Coprime (128 : ℕ).factorial)
private theorem testPrime_iff {i : ℕ} (small : i ≤ 16384) : testPrime i = true ↔ i.Prime := by
  unfold testPrime
  split
  · simp
  · rename_i large
    rw [decide_eq_true_eq]
    refine ⟨fun cp => ?_,fun p => p.coprime_factorial_of_lt (by omega)⟩
    by_contra np
    have lt := (Nat.coprime_factorial_iff (by omega : i ≠ 1)).mp cp
    have sq := Nat.minFac_sq_le_self (by omega : 0 < i) np
    nlinarith

private def runPi : ℕ → ℕ → ℕ
  | 0, a => a
  | i+1, a => runPi i (a + if testPrime i then 1 else 0)

private theorem runPi_correct {n : ℕ} (small : n ≤ 16385) (a : ℕ) :
    runPi n a = n.primeCounting' + a := by
  induction n generalizing a with
  | zero => simp [runPi,Nat.primeCounting']
  | succ i ih =>
    rw [runPi,ih (by omega)]
    change Nat.count Nat.Prime i + _ = Nat.count Nat.Prime (i+1) + _
    simp only [Nat.count_succ,testPrime_iff (by omega : i ≤ 16384)]
    omega

private def tabPi (i : ℕ) : ℕ := runPi (i+1) 0
private theorem tabPi_correct {i : ℕ} (small : i ≤ 16384) :
    tabPi i = i.primeCounting := by
  unfold tabPi
  rw [runPi_correct (by omega : i+1 ≤ 16385),Nat.add_zero]
  rfl

/-- Monotone endpoint bounds. Only the eight endpoints and their
derived prime counts are needed, not a separate test at every X. -/
private def blockOK (l u s a : ℕ) : Bool :=
  let k := tabPi s
  let d := s+2*(k+2)
  let b := u/3+2*k+2
  decide (l ≤ u ∧ u ≤ 16384 ∧ s ≤ 128 ∧ d ≤ 16384 ∧ b ≤ 16384 ∧
    u < (s+1)*(s+1) ∧ u/6+(k+2) < 5^a ∧
    2*(tabPi d + k*a) + 2*k + (tabPi b - tabPi (l/4)) < tabPi l - tabPi b)

private theorem early_block {l u s a X : ℕ} (ok : blockOK l u s a = true)
    (lo : l ≤ X) (hi : X ≤ u) (start : 2400 < X) (even : 2 ∣ X) :
    X ∈ terms (X-4) := by
  simp only [blockOK,decide_eq_true_eq] at ok
  obtain ⟨_,um,sm,dm,bm,sq,log,gap⟩ := ok
  rw [tabPi_correct dm,tabPi_correct bm,tabPi_correct (by omega : l/4 ≤ 16384),
      tabPi_correct (by omega : l ≤ 16384),tabPi_correct (by omega : s ≤ 16384)] at gap
  rw [tabPi_correct (by omega : s ≤ 16384)] at log
  have sr : X.sqrt ≤ s := Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (lt_of_le_of_lt hi sq))
  have k := Nat.monotone_primeCounting sr
  have d := Nat.monotone_primeCounting
    (show cutoff X ≤ s+2*(s.primeCounting+2) by unfold cutoff; omega)
  have b := Nat.monotone_primeCounting
    (show X/3+2*X.sqrt.primeCounting+2 ≤ u/3+2*s.primeCounting+2 by omega)
  have lc := Nat.monotone_primeCounting lo
  have ll := Nat.monotone_primeCounting (show l/4 ≤ X/4 by omega)
  have lim : chargeCap X ≤ a := by
    have h := Nat.log_lt_of_lt_pow (b:=5) (x:=a)
      (by omega : X/6+(X.sqrt.primeCounting+2) ≠ 0) (by omega)
    unfold chargeCap
    omega
  have mul := Nat.mul_le_mul k lim
  apply early_of_surplus start even
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block0 : blockOK 5000 5336 73 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block1 : blockOK 5337 5918 76 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block2 : blockOK 5919 6752 82 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block3 : blockOK 6753 7920 88 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block4 : blockOK 7921 9746 98 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block5 : blockOK 9747 12206 110 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block6 : blockOK 12207 16128 126 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem block7 : blockOK 16129 16384 128 5 = true := by decide +kernel

theorem early_medium {X : ℕ} (lo : 5000 ≤ X) (hi : X ≤ 16384) (even : 2 ∣ X) :
    X ∈ terms (X-4) := by
  by_cases h0 : X ≤ 5336
  · exact early_block block0 (by omega) h0 (by omega) even
  by_cases h1 : X ≤ 5918
  · exact early_block block1 (by omega) h1 (by omega) even
  by_cases h2 : X ≤ 6752
  · exact early_block block2 (by omega) h2 (by omega) even
  by_cases h3 : X ≤ 7920
  · exact early_block block3 (by omega) h3 (by omega) even
  by_cases h4 : X ≤ 9746
  · exact early_block block4 (by omega) h4 (by omega) even
  by_cases h5 : X ≤ 12206
  · exact early_block block5 (by omega) h5 (by omega) even
  by_cases h6 : X ≤ 16128
  · exact early_block block6 (by omega) h6 (by omega) even
  exact early_block block7 (by omega) hi (by omega) even

end ShannonCrossings


-- Credit: @HMunns9526. Elementary prime interval comparison for A384275.
namespace ShannonEstimate
open Finset Nat

private def Test (X : ℕ) : Prop :=
    let K := X.sqrt.primeCounting
    let B := X/3 + 2*K + 2
    let D := X.sqrt + 2*(K+2)
    let A := 1 + Nat.log 5 (X/6 + (K+2))
    2*(D.primeCounting + K*A) + 2*K +
      (B.primeCounting - (X/4).primeCounting) < X.primeCounting - B.primeCounting



private def testPrime (i : ℕ) : Bool :=
  if i ≤ 725 then decide i.Prime else decide (i.Coprime (725 : ℕ).factorial)
private theorem testPrime_iff {i : ℕ} (small : i ≤ 524288) : testPrime i = true ↔ i.Prime := by
  unfold testPrime
  split
  · simp
  · rename_i large
    rw [decide_eq_true_eq]
    refine ⟨fun cp => ?_,fun p => p.coprime_factorial_of_lt (by omega)⟩
    by_contra np
    have lt := (Nat.coprime_factorial_iff (by omega : i ≠ 1)).mp cp
    have sq := Nat.minFac_sq_le_self (by omega : 0 < i) np
    nlinarith


private def scan : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k+1, i, a => scan k (i+1) (a + if testPrime (i+1) then 1 else 0)

private theorem scan_correct {k i a : ℕ} (small : i+k ≤ 524288) (ha : i.primeCounting = a) :
    (i+k).primeCounting = scan k i a := by
  induction k generalizing i a with
  | zero => exact ha
  | succ k ih =>
    rw [scan,show i+(k+1)=i+1+k by omega]
    apply ih (by omega)
    change Nat.count Nat.Prime (i+1+1) = _
    change Nat.count Nat.Prime (i+1) = a at ha
    simp only [Nat.count_succ Nat.Prime (i+1),ha,testPrime_iff (by omega : i+1 ≤ 524288)]

private theorem pc0 : Nat.primeCounting 0 = 0 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc148 : Nat.primeCounting 148 = 34 :=
  (scan_correct (k:=148) (by decide : 0+148 ≤ 524288) pc0).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc176 : Nat.primeCounting 176 = 40 :=
  (scan_correct (k:=28) (by decide : 148+28 ≤ 524288) pc148).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc212 : Nat.primeCounting 212 = 47 :=
  (scan_correct (k:=36) (by decide : 176+36 ≤ 524288) pc176).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc220 : Nat.primeCounting 220 = 47 :=
  (scan_correct (k:=8) (by decide : 212+8 ≤ 524288) pc212).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc260 : Nat.primeCounting 260 = 55 :=
  (scan_correct (k:=40) (by decide : 220+40 ≤ 524288) pc220).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc310 : Nat.primeCounting 310 = 63 :=
  (scan_correct (k:=50) (by decide : 260+50 ≤ 524288) pc260).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc319 : Nat.primeCounting 319 = 66 :=
  (scan_correct (k:=9) (by decide : 310+9 ≤ 524288) pc310).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc374 : Nat.primeCounting 374 = 74 :=
  (scan_correct (k:=55) (by decide : 319+55 ≤ 524288) pc319).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc390 : Nat.primeCounting 390 = 77 :=
  (scan_correct (k:=16) (by decide : 374+16 ≤ 524288) pc374).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc455 : Nat.primeCounting 455 = 87 :=
  (scan_correct (k:=65) (by decide : 390+65 ≤ 524288) pc390).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc478 : Nat.primeCounting 478 = 91 :=
  (scan_correct (k:=23) (by decide : 455+23 ≤ 524288) pc455).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc548 : Nat.primeCounting 548 = 101 :=
  (scan_correct (k:=70) (by decide : 478+70 ≤ 524288) pc478).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc586 : Nat.primeCounting 586 = 106 :=
  (scan_correct (k:=38) (by decide : 548+38 ≤ 524288) pc548).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc664 : Nat.primeCounting 664 = 121 :=
  (scan_correct (k:=78) (by decide : 586+78 ≤ 524288) pc586).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc718 : Nat.primeCounting 718 = 127 :=
  (scan_correct (k:=54) (by decide : 664+54 ≤ 524288) pc664).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc724 : Nat.primeCounting 724 = 128 :=
  (scan_correct (k:=6) (by decide : 718+6 ≤ 524288) pc718).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc802 : Nat.primeCounting 802 = 139 :=
  (scan_correct (k:=78) (by decide : 724+78 ≤ 524288) pc724).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc976 : Nat.primeCounting 976 = 164 :=
  (scan_correct (k:=174) (by decide : 802+174 ≤ 524288) pc802).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc984 : Nat.primeCounting 984 = 166 :=
  (scan_correct (k:=8) (by decide : 976+8 ≤ 524288) pc976).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc4096 : Nat.primeCounting 4096 = 564 :=
  (scan_correct (k:=3112) (by decide : 984+3112 ≤ 524288) pc984).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc5549 : Nat.primeCounting 5549 = 732 :=
  (scan_correct (k:=1453) (by decide : 4096+1453 ≤ 524288) pc4096).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc7468 : Nat.primeCounting 7468 = 945 :=
  (scan_correct (k:=1919) (by decide : 5549+1919 ≤ 524288) pc5549).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc7760 : Nat.primeCounting 7760 = 985 :=
  (scan_correct (k:=292) (by decide : 7468+292 ≤ 524288) pc7468).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc10428 : Nat.primeCounting 10428 = 1275 :=
  (scan_correct (k:=2668) (by decide : 7760+2668 ≤ 524288) pc7760).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc11318 : Nat.primeCounting 11318 = 1368 :=
  (scan_correct (k:=890) (by decide : 10428+890 ≤ 524288) pc10428).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc15186 : Nat.primeCounting 15186 = 1772 :=
  (scan_correct (k:=3868) (by decide : 11318+3868 ≤ 524288) pc11318).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc16384 : Nat.primeCounting 16384 = 1900 :=
  (scan_correct (k:=1198) (by decide : 15186+1198 ≤ 524288) pc15186).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc16977 : Nat.primeCounting 16977 = 1956 :=
  (scan_correct (k:=593) (by decide : 16384+593 ≤ 524288) pc16384).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc22197 : Nat.primeCounting 22197 = 2489 :=
  (scan_correct (k:=5220) (by decide : 16977+5220 ≤ 524288) pc16977).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc22748 : Nat.primeCounting 22748 = 2542 :=
  (scan_correct (k:=551) (by decide : 22197+551 ≤ 524288) pc22197).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc25466 : Nat.primeCounting 25466 = 2808 :=
  (scan_correct (k:=2718) (by decide : 22748+2718 ≤ 524288) pc22748).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc31041 : Nat.primeCounting 31041 = 3344 :=
  (scan_correct (k:=5575) (by decide : 25466+5575 ≤ 524288) pc25466).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc34088 : Nat.primeCounting 34088 = 3644 :=
  (scan_correct (k:=3047) (by decide : 31041+3047 ≤ 524288) pc31041).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc38199 : Nat.primeCounting 38199 = 4032 :=
  (scan_correct (k:=4111) (by decide : 34088+4111 ≤ 524288) pc34088).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc45272 : Nat.primeCounting 45272 = 4696 :=
  (scan_correct (k:=7073) (by decide : 38199+7073 ≤ 524288) pc38199).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc51088 : Nat.primeCounting 51088 = 5229 :=
  (scan_correct (k:=5816) (by decide : 45272+5816 ≤ 524288) pc45272).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc57299 : Nat.primeCounting 57299 = 5811 :=
  (scan_correct (k:=6211) (by decide : 51088+6211 ≤ 524288) pc51088).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc67909 : Nat.primeCounting 67909 = 6763 :=
  (scan_correct (k:=10610) (by decide : 57299+10610 ≤ 524288) pc57299).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc76582 : Nat.primeCounting 76582 = 7533 :=
  (scan_correct (k:=8673) (by decide : 67909+8673 ≤ 524288) pc67909).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc85948 : Nat.primeCounting 85948 = 8360 :=
  (scan_correct (k:=9366) (by decide : 76582+9366 ≤ 524288) pc76582).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc97948 : Nat.primeCounting 97948 = 9414 :=
  (scan_correct (k:=12000) (by decide : 85948+12000 ≤ 524288) pc85948).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc101864 : Nat.primeCounting 101864 = 9753 :=
  (scan_correct (k:=3916) (by decide : 97948+3916 ≤ 524288) pc97948).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc113864 : Nat.primeCounting 113864 = 10777 :=
  (scan_correct (k:=12000) (by decide : 101864+12000 ≤ 524288) pc101864).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc114812 : Nat.primeCounting 114812 = 10859 :=
  (scan_correct (k:=948) (by decide : 113864+948 ≤ 524288) pc113864).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc126812 : Nat.primeCounting 126812 = 11888 :=
  (scan_correct (k:=12000) (by decide : 114812+12000 ≤ 524288) pc114812).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc128923 : Nat.primeCounting 128923 = 12066 :=
  (scan_correct (k:=2111) (by decide : 126812+2111 ≤ 524288) pc126812).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc140923 : Nat.primeCounting 140923 = 13092 :=
  (scan_correct (k:=12000) (by decide : 128923+12000 ≤ 524288) pc128923).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc152797 : Nat.primeCounting 152797 = 14090 :=
  (scan_correct (k:=11874) (by decide : 140923+11874 ≤ 524288) pc140923).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc164797 : Nat.primeCounting 164797 = 15081 :=
  (scan_correct (k:=12000) (by decide : 152797+12000 ≤ 524288) pc152797).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc172153 : Nat.primeCounting 172153 = 15678 :=
  (scan_correct (k:=7356) (by decide : 164797+7356 ≤ 524288) pc164797).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc175020 : Nat.primeCounting 175020 = 15918 :=
  (scan_correct (k:=2867) (by decide : 172153+2867 ≤ 524288) pc172153).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc187020 : Nat.primeCounting 187020 = 16917 :=
  (scan_correct (k:=12000) (by decide : 175020+12000 ≤ 524288) pc175020).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc199020 : Nat.primeCounting 199020 = 17907 :=
  (scan_correct (k:=12000) (by decide : 187020+12000 ≤ 524288) pc187020).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc211020 : Nat.primeCounting 211020 = 18892 :=
  (scan_correct (k:=12000) (by decide : 199020+12000 ≤ 524288) pc199020).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc223020 : Nat.primeCounting 223020 = 19860 :=
  (scan_correct (k:=12000) (by decide : 211020+12000 ≤ 524288) pc211020).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc229196 : Nat.primeCounting 229196 = 20363 :=
  (scan_correct (k:=6176) (by decide : 223020+6176 ≤ 524288) pc223020).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc241196 : Nat.primeCounting 241196 = 21317 :=
  (scan_correct (k:=12000) (by decide : 229196+12000 ≤ 524288) pc229196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc253196 : Nat.primeCounting 253196 = 22292 :=
  (scan_correct (k:=12000) (by decide : 241196+12000 ≤ 524288) pc241196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc265196 : Nat.primeCounting 265196 = 23246 :=
  (scan_correct (k:=12000) (by decide : 253196+12000 ≤ 524288) pc253196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc277196 : Nat.primeCounting 277196 = 24218 :=
  (scan_correct (k:=12000) (by decide : 265196+12000 ≤ 524288) pc265196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc289196 : Nat.primeCounting 289196 = 25162 :=
  (scan_correct (k:=12000) (by decide : 277196+12000 ≤ 524288) pc277196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc301196 : Nat.primeCounting 301196 = 26097 :=
  (scan_correct (k:=12000) (by decide : 289196+12000 ≤ 524288) pc289196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc313196 : Nat.primeCounting 313196 = 27048 :=
  (scan_correct (k:=12000) (by decide : 301196+12000 ≤ 524288) pc301196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc325196 : Nat.primeCounting 325196 = 28023 :=
  (scan_correct (k:=12000) (by decide : 313196+12000 ≤ 524288) pc313196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc337196 : Nat.primeCounting 337196 = 28969 :=
  (scan_correct (k:=12000) (by decide : 325196+12000 ≤ 524288) pc325196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc343795 : Nat.primeCounting 343795 = 29483 :=
  (scan_correct (k:=6599) (by decide : 337196+6599 ≤ 524288) pc337196).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc355795 : Nat.primeCounting 355795 = 30440 :=
  (scan_correct (k:=12000) (by decide : 343795+12000 ≤ 524288) pc343795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc367795 : Nat.primeCounting 367795 = 31369 :=
  (scan_correct (k:=12000) (by decide : 355795+12000 ≤ 524288) pc355795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc379795 : Nat.primeCounting 379795 = 32282 :=
  (scan_correct (k:=12000) (by decide : 367795+12000 ≤ 524288) pc367795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc391795 : Nat.primeCounting 391795 = 33210 :=
  (scan_correct (k:=12000) (by decide : 379795+12000 ≤ 524288) pc379795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc403795 : Nat.primeCounting 403795 = 34136 :=
  (scan_correct (k:=12000) (by decide : 391795+12000 ≤ 524288) pc391795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc415795 : Nat.primeCounting 415795 = 35063 :=
  (scan_correct (k:=12000) (by decide : 403795+12000 ≤ 524288) pc403795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc427795 : Nat.primeCounting 427795 = 35985 :=
  (scan_correct (k:=12000) (by decide : 415795+12000 ≤ 524288) pc415795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc439795 : Nat.primeCounting 439795 = 36924 :=
  (scan_correct (k:=12000) (by decide : 427795+12000 ≤ 524288) pc427795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc451795 : Nat.primeCounting 451795 = 37856 :=
  (scan_correct (k:=12000) (by decide : 439795+12000 ≤ 524288) pc439795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc463795 : Nat.primeCounting 463795 = 38737 :=
  (scan_correct (k:=12000) (by decide : 451795+12000 ≤ 524288) pc451795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc475795 : Nat.primeCounting 475795 = 39686 :=
  (scan_correct (k:=12000) (by decide : 463795+12000 ≤ 524288) pc463795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc487795 : Nat.primeCounting 487795 = 40591 :=
  (scan_correct (k:=12000) (by decide : 475795+12000 ≤ 524288) pc475795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc499795 : Nat.primeCounting 499795 = 41525 :=
  (scan_correct (k:=12000) (by decide : 487795+12000 ≤ 524288) pc487795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc511795 : Nat.primeCounting 511795 = 42429 :=
  (scan_correct (k:=12000) (by decide : 499795+12000 ≤ 524288) pc499795).trans (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem pc515693 : Nat.primeCounting 515693 = 42716 :=
  (scan_correct (k:=3898) (by decide : 511795+3898 ≤ 524288) pc511795).trans (by decide +kernel)

private theorem block {l u s k b d a X : ℕ} (ks : s.primeCounting = k)
    (sq : u < (s+1)*(s+1)) (bd : b = u/3+2*k+2) (dd : d = s+2*(k+2))
    (lg : u/6+(k+2) < 5^a)
    (gap : 2*(d.primeCounting+k*a)+2*k+(b.primeCounting-(l/4).primeCounting) <
         l.primeCounting-b.primeCounting)
    (lo : l ≤ X) (hi : X ≤ u) : Test X := by
  have sr : X.sqrt ≤ s := Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (lt_of_le_of_lt hi sq))
  have hk := Nat.monotone_primeCounting sr
  rw [ks] at hk
  have hD := Nat.monotone_primeCounting (show X.sqrt+2*(X.sqrt.primeCounting+2) ≤ d by omega)
  have hB := Nat.monotone_primeCounting (show X/3+2*X.sqrt.primeCounting+2 ≤ b by omega)
  have lc := Nat.monotone_primeCounting lo
  have ll := Nat.monotone_primeCounting (show l/4 ≤ X/4 by omega)
  have log := Nat.log_lt_of_lt_pow (b:=5) (x:=a)
    (by omega : X/6+(X.sqrt.primeCounting+2) ≠ 0) (by omega)
  have mul := Nat.mul_le_mul hk (show 1+Nat.log 5 (X/6+(X.sqrt.primeCounting+2)) ≤ a by omega)
  unfold Test
  dsimp only
  omega

private theorem medium {X : ℕ} (lo : 16384 ≤ X) (hi : X ≤ 524288) : Test X := by
  by_cases h0 : X ≤ 22196
  · refine block (l:=16384) (u:=22196) (b:=7468) (d:=220) (a:=6) pc148 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h0
    rw [show 16384/4 = 4096 by decide,pc220,pc7468,pc4096,pc16384]
    decide
  by_cases h1 : X ≤ 31040
  · refine block (l:=22197) (u:=31040) (b:=10428) (d:=260) (a:=6) pc176 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h1
    rw [show 22197/4 = 5549 by decide,pc260,pc10428,pc5549,pc22197]
    decide
  by_cases h2 : X ≤ 45271
  · refine block (l:=31041) (u:=45271) (b:=15186) (d:=310) (a:=6) pc212 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h2
    rw [show 31041/4 = 7760 by decide,pc310,pc15186,pc7760,pc31041]
    decide
  by_cases h3 : X ≤ 67908
  · refine block (l:=45272) (u:=67908) (b:=22748) (d:=374) (a:=6) pc260 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h3
    rw [show 45272/4 = 11318 by decide,pc374,pc22748,pc11318,pc45272]
    decide
  by_cases h4 : X ≤ 101863
  · refine block (l:=67909) (u:=101863) (b:=34088) (d:=455) (a:=7) pc319 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h4
    rw [show 67909/4 = 16977 by decide,pc455,pc34088,pc16977,pc67909]
    decide
  by_cases h5 : X ≤ 152796
  · refine block (l:=101864) (u:=152796) (b:=51088) (d:=548) (a:=7) pc390 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h5
    rw [show 101864/4 = 25466 by decide,pc548,pc51088,pc25466,pc101864]
    decide
  by_cases h6 : X ≤ 229195
  · refine block (l:=152797) (u:=229195) (b:=76582) (d:=664) (a:=7) pc478 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h6
    rw [show 152797/4 = 38199 by decide,pc664,pc76582,pc38199,pc152797]
    decide
  by_cases h7 : X ≤ 343794
  · refine block (l:=229196) (u:=343794) (b:=114812) (d:=802) (a:=7) pc586 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h7
    rw [show 229196/4 = 57299 by decide,pc802,pc114812,pc57299,pc229196]
    decide
  by_cases h8 : X ≤ 515692
  · refine block (l:=343795) (u:=515692) (b:=172153) (d:=976) (a:=8) pc718 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h8
    rw [show 343795/4 = 85948 by decide,pc976,pc172153,pc85948,pc343795]
    decide
  by_cases h9 : X ≤ 524288
  · refine block (l:=515693) (u:=524288) (b:=175020) (d:=984) (a:=8) pc724 (by decide) (by decide) (by decide) (by decide) ?_ (by omega) h9
    rw [show 515693/4 = 128923 by decide,pc984,pc175020,pc128923,pc515693]
    decide
  omega

private def part (m k p : ℕ) := p ^ (m.choose k).factorization p

private theorem part_prod {m k X : ℕ} (km : k ≤ m) (mx : m ≤ X) :
    (∏ p ∈ X.primesLE, part m k p) = m.choose k := by
  change (∏ p ∈ (range (X+1)).filter Nat.Prime, part m k p) = _
  have allp : (∏ p ∈ (range (X+1)).filter Nat.Prime, part m k p) =
      ∏ p ∈ range (X+1), part m k p := by
    apply Finset.prod_filter_of_ne
    intro p _ ne
    by_contra np
    simp [part,Nat.factorization_eq_zero_of_not_prime _ np] at ne
  rw [allp,← Nat.prod_pow_factorization_choose m k km]
  symm
  apply Finset.prod_subset (Finset.range_mono (by omega))
  intro p _ miss
  have gt : m < p := by simp at miss; omega
  simp [Nat.factorization_choose_eq_zero_of_lt gt]

private theorem fac_once {p n : ℕ} (hp : p.Prime) (lt : n < p^2) :
    n.factorial.factorization p = n/p := by
  by_cases nz : n = 0
  · simp [nz]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow nz lt)]
  simp [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]

private theorem carry {p m k : ℕ} (hp : p.Prime) (km : k ≤ m) (lt : m < p^2) :
    (m.choose k).factorization p + k/p + (m-k)/p = m/p := by
  have h := congrArg (fun a : ℕ => a.factorization p) (Nat.choose_mul_factorial_mul_factorial km)
  simp only [Nat.factorization_mul (Nat.mul_ne_zero (Nat.choose_ne_zero km) (Nat.factorial_ne_zero k))
    (Nat.factorial_ne_zero (m-k)),Nat.factorization_mul (Nat.choose_ne_zero km)
    (Nat.factorial_ne_zero k), Finsupp.coe_add, Pi.add_apply,
    fac_once hp lt,fac_once hp (show k < p^2 by omega),
    fac_once hp (show m-k < p^2 by omega)] at h
  exact h

private theorem floor_swap (n p d : ℕ) (hd : 0 < d) :
    (d*n)/p/d = n/p := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm p d, Nat.mul_div_mul_left _ _ hd]

/-- Above the square root the valuation difference is periodic in
floor(6n/p), with values 0, 1, 1, -1, -1, 0 modulo six. -/
private theorem valuations {p n : ℕ} (hp : p.Prime) (big : 6*n < p^2) :
    let a := (Nat.choose (6*n) (3*n)).factorization p
    let b := (Nat.choose (3*n) n).factorization p
    let c := (Nat.choose (2*n) n).factorization p
    a+b ≤ c+c+1 ∧ (n < p → p ≤ 2*n → a+b ≤ c+c) ∧
    (3*p ≤ 6*n → 6*n < 4*p → a+b+1 ≤ c+c) := by
  dsimp only
  have h1 := carry hp (show 3*n ≤ 6*n by omega) big
  have h2 := carry hp (show n ≤ 3*n by omega) (by omega)
  have h3 := carry hp (show n ≤ 2*n by omega) (by omega)
  rw [show 6*n-3*n=3*n by omega] at h1
  rw [show 3*n-n=2*n by omega] at h2
  rw [show 2*n-n=n by omega] at h3
  have c2 := floor_swap (3*n) p 2 (by decide)
  rw [← mul_assoc] at c2
  have c3 := floor_swap (2*n) p 3 (by decide)
  rw [← mul_assoc] at c3
  have c6 := floor_swap n p 6 (by decide)
  norm_num at c2 c3
  refine ⟨?_,?_,?_⟩
  · omega
  · intro gt le
    have small := Nat.div_eq_of_lt gt
    have lo := (Nat.le_div_iff_mul_le hp.pos).mpr (show 1*p ≤ 2*n by omega)
    omega
  · intro lo hi
    have eq : 6*n/p = 3 := Nat.div_eq_of_lt_le lo hi
    omega

private theorem factor_le {p n X : ℕ} (hn : 16 ≤ n) (nx : 6*n ≤ X) (hp : p ∈ X.primesLE) :
    part (6*n) (3*n) p * part (3*n) n p *
      (if X/4 < p ∧ p ≤ 2*n then X else 1) ≤
    (part (2*n) n p * part (2*n) n p) *
      (if p ≤ X.sqrt then X^2 else 1) * (if p ≤ n then p else 1) *
      (if 2*n < p then X else 1) * (if X/4 < p ∧ p ≤ 2*n then 4 else 1) := by
  obtain ⟨px,pp⟩ := Nat.mem_primesLE.mp hp
  have pp0 := pp.pos
  have xpos : 0 < X := by omega
  have one : 1 ≤ part (2*n) n p := Nat.pow_pos pp0
  have one2 := Nat.mul_le_mul one one
  have v : X.sqrt < X/4 := by
    apply Nat.sqrt_lt.mpr
    have lo : 20 ≤ X/4 := by omega
    nlinarith [show X < (X/4+1)*4 by omega]
  by_cases sm : p ≤ X.sqrt
  · have a : part (6*n) (3*n) p ≤ X :=
      (Nat.pow_factorization_choose_le (by omega : 0 < 6*n)).trans nx
    have b : part (3*n) n p ≤ X :=
      (Nat.pow_factorization_choose_le (by omega : 0 < 3*n)).trans (by omega)
    rw [if_pos sm,if_neg (show ¬(X/4 < p ∧ p ≤ 2*n) by omega),if_neg (show ¬(X/4 < p ∧ p ≤ 2*n) by omega)]
    simp only [mul_one,sq]
    exact (Nat.mul_le_mul a b).trans (by
      apply le_trans (Nat.le_mul_of_pos_left _ (by exact one2 : 0 < part (2*n) n p * part (2*n) n p))
      apply le_trans (Nat.le_mul_of_pos_right _ (show 0 < (if p ≤ n then p else 1) by split <;> omega))
      exact Nat.le_mul_of_pos_right _ (by split <;> omega))
  rw [if_neg sm,mul_one]
  obtain ⟨all,mid,neg⟩ := valuations (n:=n) pp (by
    have := Nat.sqrt_lt.mp (lt_of_not_ge sm)
    rw [sq]; omega)
  unfold part
  rw [← pow_add,← pow_add]
  by_cases special : X/4 < p ∧ p ≤ 2*n
  · simp only [if_pos special, if_neg (show ¬ p ≤ n by omega),if_neg (show ¬2*n < p by omega),mul_one]
    have h := Nat.pow_le_pow_right pp0 (neg (by omega) (by omega))
    rw [pow_succ] at h
    exact (Nat.mul_le_mul_left _ (show X ≤ p*4 by omega)).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right 4 h)
  simp only [if_neg special,mul_one]
  have h := Nat.pow_le_pow_right pp0 all
  rw [pow_succ] at h
  by_cases pn : p ≤ n
  · simpa only [if_pos pn,if_neg (show ¬2*n < p by omega),mul_one] using h
  rw [if_neg pn,mul_one]
  split
  · exact h.trans (Nat.mul_le_mul_left _ px)
  · rw [mul_one]; exact Nat.pow_le_pow_right pp0 (mid (by omega) (by omega))

private theorem filter_primes {u X : ℕ} (h : u ≤ X) :
    X.primesLE.filter (fun p => p ≤ u) = u.primesLE := by
  ext p
  simp only [mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun a => ⟨⟨a.1.trans h,a.2⟩,a.1⟩⟩

private theorem interval_card {l u X : ℕ} (h : u ≤ X) (hl : l ≤ u) :
    (X.primesLE.filter (fun p => l < p ∧ p ≤ u)).card = u.primeCounting - l.primeCounting := by
  have eq : X.primesLE.filter (fun p => l < p ∧ p ≤ u) = u.primesLE \ l.primesLE := by
    ext p
    simp only [mem_filter,mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,pr⟩,lt,le⟩
      exact ⟨⟨le,pr⟩,fun a => lt.not_ge a.1⟩
    · rintro ⟨⟨le,pr⟩,neg⟩
      exact ⟨⟨le.trans h,pr⟩,lt_of_not_ge (fun z => neg ⟨z,pr⟩),le⟩
  rw [eq,Finset.card_sdiff_of_subset (Nat.primesLE_mono hl),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

private theorem high_card {l X : ℕ} (h : l ≤ X) :
    (X.primesLE.filter (fun p => l < p)).card = X.primeCounting - l.primeCounting := by
  have eq : X.primesLE.filter (fun p => l < p) = X.primesLE.filter (fun p => l < p ∧ p ≤ X) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun a => ⟨a.1,a.2,a.1.1⟩,fun a => ⟨a.1,a.2.1⟩⟩
  rw [eq,interval_card le_rfl h]

private theorem product_bound {X n : ℕ} (hn : 16 ≤ n) (nx : 6*n ≤ X) (xn : X < 6*n+6) :
    let m := (2*n).primeCounting - (X/4).primeCounting
    let r := X.primeCounting - (2*n).primeCounting
    (6*n).choose (3*n) * (3*n).choose n * X^m ≤
      ((2*n).choose n * (2*n).choose n) * (X^2)^X.sqrt.primeCounting *
        4^n * X^r * 4^m := by
  dsimp only
  have h := Finset.prod_le_prod' (s:=X.primesLE) (fun p hp => factor_le hn nx hp)
  simp only [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,
    part_prod (show 3*n ≤ 6*n by omega) nx,part_prod (show n ≤ 3*n by omega) (show 3*n ≤ X by omega),
    part_prod (show n ≤ 2*n by omega) (show 2*n ≤ X by omega),
    filter_primes (show n ≤ X by omega),filter_primes (Nat.sqrt_le_self X),
    Nat.primesLE_card_eq_primeCounting,high_card (show 2*n ≤ X by omega),
    interval_card (show 2*n ≤ X by omega) (show X/4 ≤ 2*n by omega),
    ← primorial_eq_prod_primesLE] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow n))))

/-- Compare the two prime intervals on the scale of powers of two. -/
private theorem comparison {X n e : ℕ} (hn : 16 ≤ n) (nx : 6*n ≤ X) (xn : X < 6*n+6)
    (xe : X ≤ 2^e) :
    let m := (2*n).primeCounting - (X/4).primeCounting
    let r := X.primeCounting - (2*n).primeCounting
    2*n < 2*m + e*(2*X.sqrt.primeCounting + r + 1 - m) := by
  let m := (2*n).primeCounting - (X/4).primeCounting
  let r := X.primeCounting - (2*n).primeCounting
  let k := X.sqrt.primeCounting
  let c := (2*n).choose n
  have cp : 0 < c := Nat.choose_pos (by omega)
  have H := product_bound hn nx xn
  have lb : 4^(3*n) < 3*n * (6*n).choose (3*n) := by
    have h := Nat.four_pow_lt_mul_centralBinom (3*n) (by omega)
    rwa [Nat.centralBinom,show 2*(3*n)=6*n by omega] at h
  have cb : c ≤ 4^n := Nat.centralBinom_le_four_pow n
  have cm : c ≤ (3*n).choose n := Nat.choose_le_choose n (by omega)
  have px : 0 < X := by omega
  have start : 4^(3*n)*c*X^m < X* (c*c*(X^2)^k*4^n*X^r*4^m) := by
    calc
      _ < 3*n * (6*n).choose (3*n)*c*X^m :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lb cp) (Nat.pow_pos px)
      _ = 3*n * ((6*n).choose (3*n)*c*X^m) := by ring
      _ ≤ X * ((6*n).choose (3*n)*(3*n).choose n*X^m) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cm))
      _ ≤ _ := Nat.mul_le_mul_left X H
  have cut : 4^n*X^m < X^(2*k+r+1)*4^m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4^(2*n)*c)
    calc
      _ = 4^(3*n)*c*X^m := by rw [show 3*n=2*n+n by omega,pow_add]; ring
      _ < _ := start
      _ = X*(c*c)*(X^2)^k*4^n*X^r*4^m := by ring
      _ ≤ X*(c*4^n)*(X^2)^k*4^n*X^r*4^m := by gcongr
      _ = _ := by rw [show 2*n=n+n by omega,pow_add, pow_succ X (2*k+r), pow_add X (2*k) r, pow_mul X 2 k]; ring
  have fin : 4^n < 4^m*(2^e)^(2*k+r+1-m) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=X^m)
    refine cut.trans_le ?_
    calc
      _ ≤ X^((2*k+r+1-m)+m)*4^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right px (by omega))
      _ = (4^m * X^(2*k+r+1-m))*X^m := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_mul,← pow_add] at fin
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp fin

private theorem window6 {l h : ℕ} (start : 6 ≤ l) (lh : l ≤ h) :
    h.primeCounting ≤ l.primeCounting + 2*((h-l)/6+1) := by
  have s := Nat.primeCounting'_add_le (by decide : 6 ≠ 0) (by omega : 6 < l+1) (h-l)
  rw [show l+1+(h-l) = h+1 by omega, show Nat.totient 6 = 2 by decide] at s
  exact s

private theorem coarse {s : ℕ} (hs : 724 ≤ s) :
    100*s.primeCounting ≤ 29*s := by
  have h := Nat.primeCounting'_add_le (by decide : 30 ≠ 0) (by decide : 30 < 31) (s-30)
  rw [show 31+(s-30) = s+1 by omega,show Nat.totient 30 = 8 by decide,
    show Nat.primeCounting' 31 = 10 by decide] at h
  change 100*(s+1).primeCounting' ≤ _
  omega

private theorem growth (l : ℕ) (lo : 19 ≤ l) :
    (11*(l+1)*(l+13)+10)^2 ≤ 100*2^l := by
  induction l, lo using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h : 5*(11*(j+1+1)*(j+1+13)+10) ≤ 6*(11*(j+1)*(j+13)+10) := by
      nlinarith
    have sq := Nat.pow_le_pow_left h 2
    rw [pow_succ 2 j]
    nlinarith only [sq,ih,Nat.zero_le (2^j)]

private theorem scale {X : ℕ} (large : 524288 ≤ X) :
    11*(Nat.log 2 X+1)*(Nat.log 2 X+1+12) ≤ 10*X.sqrt := by
  have lo := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^19 ≤ X by exact large)
  have gr := (growth _ lo).trans (Nat.mul_le_mul_left 100 (Nat.pow_log_le_self 2 (by omega : X ≠ 0)))
  have sq := Nat.lt_succ_sqrt X
  by_contra! bad
  change 10*X.sqrt < 11*(Nat.log 2 X+1)*(Nat.log 2 X+13) at bad
  have h := Nat.pow_le_pow_left (show 10*(X.sqrt+1) ≤ 11*(Nat.log 2 X+1)*(Nat.log 2 X+13)+10 by omega) 2
  nlinarith only [h,gr,sq]

private theorem cap_log {X k : ℕ} (large : 524288 ≤ X) (bound : 100*k ≤ 29*X.sqrt) :
    2*(1+Nat.log 5 (X/6+(k+2))) ≤ Nat.log 2 X+1 := by
  have sq := Nat.sqrt_le X
  have t : 724 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have lim : 4*(X/6+(k+2)) ≤ X := by
    have : 724*X.sqrt ≤ X := (Nat.mul_le_mul_right _ t).trans sq
    omega
  let u := Nat.log 5 (X/6+(k+2))
  have h : 2^(2*(1+u)) ≤ X := by
    rw [pow_mul,pow_add,pow_one]
    exact (Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_left (by decide : 4 ≤ 5) u).trans
      (Nat.pow_log_le_self 5 (by omega : X/6+(k+2) ≠ 0)))).trans lim
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) h).trans (Nat.le_succ _)

/-- The error from small primes, the logarithmic charge and endpoints
fits in the saving from the binomial coefficient comparison. -/
private theorem budget {S K J A e n m C : ℕ}
    (s : 724 ≤ S) (k : 100*K ≤ 29*S) (j : 100*J ≤ 47*S) (a : 2*A ≤ e)
    (lim : 11*e*(e+12) ≤ 10*S) (ns : S*S ≤ 6*n+5) (mc : 6*m ≤ n+14)
    (cc : C ≤ 2*J + 2*K*A + 6*K + 9) : 2*m + e*C ≤ 2*n := by
  have ka := Nat.mul_le_mul_left K a
  have ke := Nat.mul_le_mul_right e k
  have cost : 10*C ≤ 3*S*(e+12) := by
    nlinarith only [ka,ke,cc,k,j,s,Nat.zero_le (S*e)]
  have bill := Nat.mul_le_mul_left e cost
  have save := Nat.mul_le_mul_left S lim
  have fit : 11*(e*C) ≤ 3*(S*S) := by nlinarith only [bill,save]
  have nLarge : 10000 ≤ n := by nlinarith only [ns,s]
  omega

private theorem tail {X : ℕ} (large : 524288 ≤ X) : Test X := by
  let S := X.sqrt
  let K := S.primeCounting
  let B := X/3+2*K+2
  let D := S+2*(K+2)
  let A := 1+Nat.log 5 (X/6+(K+2))
  let e := Nat.log 2 X+1
  let n := X/6
  let m := (2*n).primeCounting - (X/4).primeCounting
  let r := X.primeCounting - (2*n).primeCounting
  have hn : 16 ≤ n := by unfold n; omega
  have nx : 6*n ≤ X := by unfold n; omega
  have xn : X < 6*n+6 := by unfold n; omega
  have cmp : 2*n < 2*m + e*(2*K+r+1-m) :=
    comparison hn nx xn (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have ss : 724 ≤ S := Nat.le_sqrt.mpr (by omega)
  have kk : 100*K ≤ 29*S := coarse ss
  have dd : 100*D.primeCounting ≤ 47*S := by
    have h := coarse (show 724 ≤ D by unfold D; omega)
    unfold D at *
    omega
  have ns : S*S ≤ 6*n+5 := (Nat.sqrt_le X).trans (by omega)
  have sx : 724*S ≤ X := (Nat.mul_le_mul_right _ ss).trans (Nat.sqrt_le X)
  have mc : 6*m ≤ n+14 := by
    have h := window6 (by omega : 6 ≤ X/4) (by omega : X/4 ≤ 2*n)
    unfold m
    omega
  have b1 : 2*n ≤ B := by unfold B; omega
  have b2 : B ≤ X := by unfold B; omega
  have delta : B.primeCounting ≤ (2*n).primeCounting+K+4 := by
    have h := window6 (by omega : 6 ≤ 2*n) b1
    have : B-2*n ≤ 2*K+3 := by unfold B; omega
    omega
  change 2*(D.primeCounting+K*A)+2*K+(B.primeCounting-(X/4).primeCounting) <
      X.primeCounting-B.primeCounting
  by_contra! fail
  refine cmp.not_ge (budget ss kk dd (cap_log large kk) (scale large) ns mc ?_)
  have a1 := Nat.monotone_primeCounting (show X/4 ≤ 2*n by omega)
  have a2 := Nat.monotone_primeCounting b1
  have a3 := Nat.monotone_primeCounting b2
  change 2*K+r+1-m ≤ 2*D.primeCounting+2*K*A+6*K+9
  rw [mul_assoc 2 K A]
  unfold r m
  omega



theorem prime_surplus {X : ℕ} (hx : 16384 < X) : Test X := by
  by_cases small : X ≤ 524288
  · exact medium (by omega) small
  · exact tail (by omega)

end ShannonEstimate

open OMA.S_oeis_a384275

/-- Every even integer at least four appears before its own index. -/
theorem ShannonCrossings.all_even_early {X : ℕ} (start : 4 ≤ X) (ev : 2 ∣ X) :
    X ∈ terms (X-4) := by
  by_cases low : X ≤ 5000
  · exact ShannonPrefix.even_through_5000 start low ev
  by_cases mid : X ≤ 16384
  · exact ShannonCrossings.early_medium (by omega) mid ev
  exact ShannonCrossings.early_of_surplus (by omega) ev (ShannonEstimate.prime_surplus (by omega))

namespace ShannonPrefix
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem checkedFive : prefixCheckWith (fun n _ => hintAt n) 7156 1140 4997 = true := by decide +kernel

theorem fixed_through_5000 {n : ℕ} (pos : 0 < n) (hn : n ≤ 5000) :
    OMA.S_oeis_a384275.a n = n ↔ n=1 ∨ n=2 ∨ n=9 :=
  (certified_prefix (by decide) (by decide) checkedFive).1 n pos hn
end ShannonPrefix

namespace ShannonCrossings
open OMA.S_oeis_a384275

/-- A multiple larger than the first double has an older witness. -/
private theorem forced_drop {m r t k : ℕ} (hp : r.Prime) (div : r ∣ m)
    (big : 2*r < m) (miss : m ∉ terms t) (kt : k ≤ t)
    (hi : m < value k) (fac : r ∣ value k) : value (k+1) ≤ m := by
  have pos : 0 < m := by omega
  apply greedy pos (fun h => miss (terms_mono kt h)) (gcd_gt_one hp.one_lt div fac pos)
  cases k with
  | zero =>
    rw [value_zero] at hi
    have := hp.two_le
    omega
  | succ k =>
    by_cases seen : ∃ x ∈ terms k, r ∣ x
    · obtain ⟨x,hx,dx⟩ := seen
      exact ⟨x,hx,gcd_gt_one hp.one_lt div dx pos⟩
    · have eq : value (k+1) = 2*r := ShannonFixedPoints.first_multiple_is_double hp
        (fun x hx d => seen ⟨x,hx,d⟩) fac
      omega

private def lagBudget (m : ℕ) := 3*m.sqrt.primeCounting + 40

private def threeLag (t : ℕ) : Prop :=
  ∀ w, 15 ≤ w → 3 ∣ w → w ∉ terms t → ∀ y,
    (∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t) → y ≤ w + 6*lagBudget w

/-- For an upward step from a prime s, pair it with the fall from 3s or
the fall from 4s. If neither is possible, 3s was still missing at an
earlier time when every positive even through m was already used. -/
private theorem pair_or_window {m r t k : ℕ} (start : 15 ≤ m)
    (hp : r.Prime) (odd : 2 < r) (ih : ∀ j < t, threeLag j)
    (kt : k < t) (sp : (value k).Prime) (ne : value k ≠ r)
    (lo : value k ≤ m) (up : m < value (k+1))
    (outside : ¬ (3*value k ≤ m ∧ m ≤ 3*value k + 6*lagBudget m)) :
    let i := if m < 3*value k then k-1 else k+1
    i ≤ t ∧ m < value i ∧ value (i+1) ≤ m ∧
      (2 ∣ value i ↔ ¬m < 3*value k) ∧ ¬ (2 ∣ value i ∧ r ∣ value i) := by
  obtain ⟨big,four⟩ := prime_crossing_step (by omega) sp up
  obtain ⟨j,rfl,pat⟩ := prime_neighbors sp big rfl
  have three := pat.1
  have so := sp.eq_two_or_odd
  have od : ¬2 ∣ value (j+2) := by omega
  have od3 : ¬2 ∣ value (j+1) := by omega
  have ev4 : 2 ∣ value (j+2+1) := by omega
  dsimp only
  split
  · rename_i high
    change j+1 ≤ t ∧ m < value (j+1) ∧ value (j+2) ≤ m ∧ _
    exact ⟨by omega,by omega,lo,by simp [od3,high],fun h => od3 h.1⟩
  · rename_i small
    refine ⟨by omega,up,?_,by simp [ev4,small],?_⟩
    · by_contra! above
      have used (z : ℕ) (zp : 0 < z) (zm : z ≤ m) (ez : 2 ∣ z) : z ∈ terms j := by
        have mem : z ∈ terms (j+2+1) := by
          by_contra missing
          have := high_even_returns zp ez missing ev4
          omega
        change z ∈ value (j+2+1) :: value (j+2) :: value (j+1) :: terms j at mem
        simp only [List.mem_cons] at mem
        rcases mem with e | e | e | h
        · omega
        · exact (od (e ▸ ez)).elim
        · exact (od3 (e ▸ ez)).elim
        · exact h
      have miss : 3*value (j+2) ∉ terms j := three ▸ (step j).1
      have bound := ih j (by omega) _ (by omega) (dvd_mul_right 3 _) miss m used
      have mono := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (le_of_not_gt small))
      unfold lagBudget at *
      omega
    · rintro ⟨_,fac⟩
      rw [four] at fac
      rcases hp.dvd_mul.mp fac with dv | dv
      · have : r ∣ 2 := (hp.dvd_mul.mp (show r ∣ 2*2 from dv)).elim id id
        have := Nat.le_of_dvd (by decide : 0 < 2) this
        omega
      · exact ne ((Nat.prime_dvd_prime_iff_eq hp sp).mp dv).symm

private theorem window_card {m : ℕ} (S : Finset ℕ)
    (data : ∀ k ∈ S, (value k).Prime ∧ 5 ≤ value k ∧
      3*value k ≤ m ∧ m ≤ 3*value k + 6*lagBudget m) :
    S.card ≤ 2*m.sqrt.primeCounting + 32 := by
  let L := (m - 6*lagBudget m)/9 - 2
  have sub : Set.MapsTo (fun k => rankSix (value k)) (↑S)
      (↑(Finset.Icc L (m/9+1))) := by
    intro k hk
    obtain ⟨_,_,lo,hi⟩ := data _ hk
    apply Finset.mem_Icc.mpr
    dsimp [L,rankSix]
    split <;> omega
  have inj : Set.InjOn (fun k => rankSix (value k)) (↑S) := by
    intro i hi j hj eq
    have a := residues_six (data _ hi).1 (data _ hi).2.1
    have b := residues_six (data _ hj).1 (data _ hj).2.1
    apply value_injective
    dsimp [rankSix] at eq
    split_ifs at eq <;> omega
  have count := Finset.card_le_card_of_injOn _ sub inj
  rw [Nat.card_Icc] at count
  dsimp [L,lagBudget] at count
  omega

set_option maxHeartbeats 1600000 in
private theorem high_factor_count {m r t : ℕ} (start : 15 ≤ m)
    (hp : r.Prime) (odd : 2 < r) (div : r ∣ m) (big : 2*r < m)
    (miss : m ∉ terms t) (ih : ∀ j < t, threeLag j) :
    ((Finset.range (t+1)).filter (fun k => (m < value k ∧ 2 ∣ value k) ∧ r ∣ value k)).card
      + 1 ≤ lagBudget m := by
  classical
  let high := (Finset.range (t+1)).filter (fun k => (m < value k ∧ 2 ∣ value k) ∧ r ∣ value k)
  let up := (Finset.range (t+1)).filter (fun k => value k ≤ m ∧ m < value (k+1))
  let down := (Finset.range (t+1)).filter (fun k => m < value k ∧ value (k+1) ≤ m)
  have balance : down.card ≤ up.card := by
    unfold up down
    rw [balanced_crossings value m (t+1) (by rw [value_zero]; omega)]
    omega
  have incl : high ⊆ down := by
    intro k hk
    obtain ⟨kt,⟨hi,_⟩,fac⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨kt,hi,forced_drop hp div big miss
      (Nat.le_of_lt_succ (Finset.mem_range.mp kt)) hi fac⟩
  let primes := up.filter (fun k => (value k).Prime)
  have comp : up.card ≤ primes.card + m.sqrt.primeCounting := by
    have eq := Finset.card_filter_add_card_filter_not (s := up) (fun k => (value k).Prime)
    have le := composite_crossing_bound m (up.filter (fun k => ¬ (value k).Prime)) (by
      intro k hk
      obtain ⟨hu,hp'⟩ := Finset.mem_filter.mp hk
      exact ⟨(Finset.mem_filter.mp hu).2.1,(Finset.mem_filter.mp hu).2.2,hp'⟩)
    unfold primes
    omega
  let win := fun k => 3*value k ≤ m ∧ m ≤ 3*value k + 6*lagBudget m
  let paid := fun k => k = t ∨ value k = r ∨ win k
  let free := primes.filter (fun k => ¬paid k)
  have size : (primes.filter paid).card ≤ 2*m.sqrt.primeCounting+34 := by
    have wc := window_card (m := m) (primes.filter win) (by
      intro k hk
      obtain ⟨p,w⟩ := Finset.mem_filter.mp hk
      obtain ⟨u,sp⟩ := Finset.mem_filter.mp p
      exact ⟨sp,(prime_crossing_step (by omega) sp (Finset.mem_filter.mp u).2.2).1,w⟩)
    have subset : (primes.filter paid).image value ⊆
        insert (value t) (insert r ((primes.filter win).image value)) := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p,h⟩ := Finset.mem_filter.mp hk
      rcases h with e | e | w
      · exact Finset.mem_insert.mpr (.inl (congrArg value e))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inl e)))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inr
          (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨p,w⟩,rfl⟩))))
    have le := Finset.card_le_card subset
    rw [Finset.card_image_of_injective _ value_injective] at le
    have := Finset.card_insert_le (value t) (insert r ((primes.filter win).image value))
    have := Finset.card_insert_le r ((primes.filter win).image value)
    have := Finset.card_image_le (s := primes.filter win) (f := value)
    omega
  let f := fun k => if m < 3*value k then k-1 else k+1
  have pair (k : ℕ) (hk : k ∈ free) :
      f k ∈ down \ high ∧ (2 ∣ value (f k) ↔ ¬m < 3*value k) ∧ 2 ≤ k := by
    obtain ⟨p,h⟩ := Finset.mem_filter.mp hk
    obtain ⟨u,sp⟩ := Finset.mem_filter.mp p
    obtain ⟨kt,lo,above⟩ := Finset.mem_filter.mp u
    have limit := Finset.mem_range.mp kt
    simp only [paid,not_or] at h
    obtain ⟨bound,hi,drop,parity,nf⟩ := pair_or_window start hp odd ih (by omega) sp h.2.1 lo above h.2.2
    obtain ⟨j,eq,_⟩ := prime_neighbors sp (prime_crossing_step (by omega) sp above).1 rfl
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le bound),hi,drop⟩,?_⟩,parity,by omega⟩
    intro hhigh
    obtain ⟨_,⟨_,ev⟩,fac⟩ := Finset.mem_filter.mp hhigh
    exact nf ⟨ev,fac⟩
  have inject : Set.InjOn f (↑free) := by
    intro i hi j hj eq
    obtain ⟨_,pi,bi⟩ := pair i hi
    obtain ⟨_,pj,bj⟩ := pair j hj
    rw [eq] at pi
    have same := pi.symm.trans pj
    unfold f at eq
    split_ifs at eq <;> omega
  have count := Finset.card_le_card_of_injOn f (t := down \ high)
    (fun i hi => (pair i hi).1) inject
  rw [Finset.card_sdiff_of_subset incl] at count
  have split : (primes.filter paid).card + free.card = primes.card :=
    Finset.card_filter_add_card_filter_not paid
  change high.card + 1 ≤ _
  unfold lagBudget
  have := Finset.card_le_card incl
  omega

private theorem lag_step {t X q y : ℕ} (start : 15 ≤ X)
    (missing : X ∉ terms t) (prime : q.Prime) (odd : 2 < q) (div : q ∣ X) (big : 2*q < X)
    (used : ∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t)
    (ih : ∀ j < t, threeLag j) :
    y ≤ X + 2*q*lagBudget X := by
  classical
  let d := 2*q
  have dp : 0 < d := Nat.mul_pos (by decide) prime.pos
  let low := Finset.Icc (X/d+1) (y/d)
  let high := (Finset.range (t+1)).filter (fun k => (X < value k ∧ 2 ∣ value k) ∧ q ∣ value k)
  have subset : low.image (fun i => i*d) ⊆ high.image value := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hi
    have big : X < i*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
    have small : i*d ≤ y := (Nat.le_div_iff_mul_le dp).mp hi
    have ev : 2 ∣ i*d := dvd_mul_of_dvd_right (dvd_mul_right 2 q) i
    have fac : q ∣ i*d := dvd_mul_of_dvd_right (dvd_mul_left q 2) i
    rcases mem_terms.mp (used _ (by omega) small ev) with (one | two) | ⟨k,kt,eq⟩
    · omega
    · omega
    · refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,eq.symm⟩
      rw [← eq]
      exact ⟨⟨big,ev⟩,fac⟩
  have count := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => i*d) from
    fun _ _ h => Nat.mul_right_cancel dp h)] at count
  have lowCount : y/d-X/d ≤ high.card := by simpa [low,Nat.card_Icc] using count

  have upper : high.card+1 ≤ lagBudget X := high_factor_count start prime odd div big missing ih
  have cap : y/d+1 ≤ X/d+lagBudget X := by omega
  have next : y < (y/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have expand := Nat.mul_le_mul_right d cap
  rw [Nat.add_mul (X/d) (lagBudget X) d] at expand
  have rem := Nat.div_mul_le_self X d
  change y ≤ X+d*lagBudget X
  rw [Nat.mul_comm d]
  omega

private theorem three_lag (t : ℕ) : threeLag t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro w hw dw miss y used
    exact lag_step hw miss Nat.prime_three (by decide) dw (by omega) used ih

/-- If w is a missing odd composite, every odd prime divisor bounds
the length of the interval of already-used even numbers above it. -/
theorem missing_composite_lag {t w y q : ℕ} (start : 15 ≤ w)
    (odd : ¬2 ∣ w) (comp : ¬w.Prime) (missing : w ∉ terms t)
    (prime : q.Prime) (div : q ∣ w)
    (used : ∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t) :
    y ≤ w + 2*q*(3*w.sqrt.primeCounting + 40) := by
  have oq : 2 < q := by
    have := prime.two_le
    exact lt_of_le_of_ne this (fun e => odd (e.symm ▸ div))
  have big : 2*q < w := by
    obtain ⟨c,rfl⟩ := div
    have cg : 2 < c := by
      by_contra! small
      interval_cases c <;> simp_all
    rw [Nat.mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left cg prime.pos
  exact lag_step start missing prime oq div big used (fun j _ => three_lag j)
end ShannonCrossings

namespace ShannonEstimate

private theorem grow40 (l : ℕ) (hl : 40 ≤ l) : (22*(l+1)*(l+13))^2 ≤ 2^l := by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have h : 5*(22*(j+1+1)*(j+1+13)) ≤ 6*(22*(j+1)*(j+13)) := by nlinarith
      have sq := Nat.pow_le_pow_left h 2
      rw [pow_succ 2 j]
      nlinarith only [sq,ih,Nat.zero_le (2^j)]

set_option maxHeartbeats 1500000 in
private theorem large_scale {X : ℕ} (large : 2^40 ≤ X) :
    22*(Nat.log 2 X+1)*(Nat.log 2 X+1+12) ≤ X.sqrt := by
  have lo : 40 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have gr := (grow40 _ lo).trans (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  rw [show Nat.log 2 X + 1 + 12 = Nat.log 2 X + 13 by omega]
  apply Nat.le_sqrt.mpr
  simpa only [pow_two] using gr

private theorem large_budget {S K J A e n m C : ℕ}
    (s : 724 ≤ S) (k : 100*K ≤ 29*S) (j : 100*J ≤ 47*S) (a : 2*A ≤ e)
    (lim : 22*e*(e+12) ≤ S) (ns : S*S ≤ 6*n+5) (mc : 6*m ≤ n+14)
    (cc : C ≤ 2*J + 2*K*A + 6*K + 9) : 4*(2*m + e*C) + (6*n+5) ≤ 8*n := by
  have ka := Nat.mul_le_mul_left K a
  have ke := Nat.mul_le_mul_right e k
  have cost : 10*C ≤ 3*S*(e+12) := by
    nlinarith only [ka,ke,cc,k,j,s,Nat.zero_le (S*e)]
  have bill := Nat.mul_le_mul_left e cost
  have save := Nat.mul_le_mul_left S lim
  have fit : 220*(e*C) ≤ 3*(S*S) := by nlinarith only [bill,save]
  have nLarge : 10000 ≤ n := by nlinarith only [ns,s]
  omega


set_option maxHeartbeats 1200000 in
private theorem large_gap {X gap : ℕ} (hx : 2^40 ≤ X)
    (deficit : X.primeCounting - (X/3+2*X.sqrt.primeCounting+2).primeCounting ≤
      2*((ShannonCrossings.cutoff X).primeCounting+X.sqrt.primeCounting*ShannonCrossings.chargeCap X)
      +2*X.sqrt.primeCounting+((X/3+2*X.sqrt.primeCounting+2).primeCounting-(X/4).primeCounting)+gap) :
    X < 4*(Nat.log 2 X+1)*gap := by
  have large : 524288 ≤ X := by omega
  let S := X.sqrt
  let K := S.primeCounting
  let B := X/3+2*K+2
  let D := S+2*(K+2)
  let A := 1+Nat.log 5 (X/6+(K+2))
  let e := Nat.log 2 X+1
  let n := X/6
  let m := (2*n).primeCounting - (X/4).primeCounting
  let r := X.primeCounting - (2*n).primeCounting
  have hn : 16 ≤ n := by unfold n; omega
  have nx : 6*n ≤ X := by unfold n; omega
  have xn : X < 6*n+6 := by unfold n; omega
  have cmp : 2*n < 2*m + e*(2*K+r+1-m) :=
    comparison hn nx xn (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have ss : 724 ≤ S := Nat.le_sqrt.mpr (by omega)
  have kk : 100*K ≤ 29*S := coarse ss
  have dd : 100*D.primeCounting ≤ 47*S := by
    have h := coarse (show 724 ≤ D by unfold D; omega)
    unfold D at *
    omega
  have ns : S*S ≤ 6*n+5 := (Nat.sqrt_le X).trans (by omega)
  have sx : 724*S ≤ X := (Nat.mul_le_mul_right _ ss).trans (Nat.sqrt_le X)
  have mc : 6*m ≤ n+14 := by
    have h := window6 (by omega : 6 ≤ X/4) (by omega : X/4 ≤ 2*n)
    unfold m
    omega
  have b1 : 2*n ≤ B := by unfold B; omega
  have b2 : B ≤ X := by unfold B; omega
  have delta : B.primeCounting ≤ (2*n).primeCounting+K+4 := by
    have h := window6 (by omega : 6 ≤ 2*n) b1
    have : B-2*n ≤ 2*K+3 := by unfold B; omega
    omega
  have a1 := Nat.monotone_primeCounting (show X/4 ≤ 2*n by omega)
  have a2 := Nat.monotone_primeCounting b1
  have a3 := Nat.monotone_primeCounting b2
  change X.primeCounting - B.primeCounting ≤
      2*(D.primeCounting+K*A)+2*K+(B.primeCounting-(X/4).primeCounting) + gap at deficit
  have cap : (2*K+r+1-m)-gap ≤ 2*D.primeCounting+2*K*A+6*K+9 := by
    rw [mul_assoc 2 K A]
    unfold r m
    omega
  have bill := large_budget ss kk dd (cap_log large kk) (large_scale hx) ns mc cap
  change 4*(2*m+e*((2*K+r+1-m)-gap)) + (6*n+5) ≤ 8*n at bill
  have add := Nat.mul_le_mul_left e (show 2*K+r+1-m ≤ (2*K+r+1-m)-gap + gap by omega)
  rw [Nat.mul_add e] at add
  change X < 4*e*gap
  rw [Nat.mul_assoc]
  omega
end ShannonEstimate
namespace ShannonCrossings
open OMA.S_oeis_a384275

private theorem six_growth (l : ℕ) (lo : 54 ≤ l) : (8*(l+1))^6 ≤ 2^l := by
  induction l, lo using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h : 10*(8*(j+1+1)) ≤ 11*(8*(j+1)) := by omega
    have pow := Nat.pow_le_pow_left h 6
    rw [Nat.mul_pow, Nat.mul_pow 11] at pow
    rw [pow_succ 2 j]
    omega

private theorem large_factor {X n p : ℕ} (hx : 2^54 ≤ X) (nx : n < X)
    (pp : 2 ≤ p)
    (cost : X < 4*(Nat.log 2 X+1)*(X-n))
    (gap : X-1 ≤ n+2*p*(3*n.sqrt.primeCounting+40)) :
    X < (8*(Nat.log 2 X+1)*p)^2 ∧ n < p^3 := by
  let e := Nat.log 2 X+1
  let S := X.sqrt
  have ss : 724 ≤ S := Nat.le_sqrt.mpr (by omega)
  have kk := ShannonEstimate.coarse ss
  have mono := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt nx.le)
  have h : 3*n.sqrt.primeCounting+41 ≤ S := by unfold S at *; omega
  have upper : X-n ≤ 2*p*S := by
    have prod := Nat.mul_le_mul_left (2*p) h
    rw [show 3*n.sqrt.primeCounting+41 = 3*n.sqrt.primeCounting+40+1 by omega,
        Nat.mul_add,Nat.mul_one] at prod
    omega
  have lt : X < 8*e*p*S := calc
    X < 4*e*(X-n) := cost
    _ ≤ 4*e*(2*p*S) := Nat.mul_le_mul_left _ upper
    _ = 8*e*p*S := by ring
  have low : S*S ≤ X := Nat.sqrt_le X
  have sl : S < 8*e*p := Nat.lt_of_mul_lt_mul_right (low.trans_lt lt)
  have sq : X < (8*e*p)^2 := by
    rw [pow_two]
    exact lt.trans_le (Nat.mul_le_mul_left _ sl.le)
  refine ⟨sq,?_⟩
  by_contra! bad
  have small : p < (8*e)^2 := by
    have lt' := (bad.trans nx.le).trans_lt sq
    rw [show p^3=p*p^2 by ring,Nat.mul_pow] at lt'
    exact Nat.lt_of_mul_lt_mul_right lt'
  have hpow := Nat.pow_le_pow_left (Nat.mul_le_mul_left (8*e) small.le) 2
  rw [show (8*e * (8*e)^2)^2 = (8*e)^6 by ring] at hpow
  have grow := six_growth _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hx)
  exact (sq.trans_le (hpow.trans (grow.trans (Nat.pow_log_le_self 2 (by omega : X ≠ 0))))).false

private theorem two_primes {n : ℕ} (hn : 2 ≤ n) (comp : ¬n.Prime)
    (small : n < n.minFac^3) : ∃ q, q.Prime ∧ n.minFac ≤ q ∧ n = n.minFac*q := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd n
  have qp : q.Prime := by
    by_contra nc
    have pos : 0 < q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at eq; omega
    have neq : q ≠ 1 := by
      intro e
      rw [e,mul_one] at eq
      exact comp (eq.symm ▸ hp)
    have div : q.minFac ∣ n := (Nat.minFac_dvd q).trans (eq ▸ dvd_mul_left q n.minFac)
    have le := Nat.minFac_le_of_dvd (Nat.minFac_prime neq).one_lt div
    have sq := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self pos nc)
    have big := Nat.mul_le_mul_left n.minFac sq
    rw [← eq] at big
    exact small.not_ge (by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using big)
  exact ⟨q,qp,Nat.minFac_le_of_dvd qp.one_lt (eq ▸ dvd_mul_left q n.minFac),eq⟩
end ShannonCrossings

namespace ShannonCrossings
open OMA.S_oeis_a384275

private theorem least_even (n : ℕ) :
    ∃ X : ℕ, n < X ∧ 2 ∣ X ∧ X ∉ terms (n-4) ∧
    (∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4)) := by
  classical
  have ex : ∃ X : ℕ, 0 < X ∧ 2 ∣ X ∧ X ∉ terms (n-4) := by
    obtain ⟨B,bound⟩ := bounded_list (terms (n-4))
    exact ⟨2*(B+1),by omega,dvd_mul_right _ _,fun h => by have := bound _ h; omega⟩
  obtain ⟨pos,ev,miss⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,ev,miss,?_⟩
  · by_contra! le
    apply miss
    by_cases small : Nat.find ex = 2
    · rw [small]
      exact List.mem_of_mem_tail (two_old _)
    exact terms_mono (Nat.sub_le_sub_right le 4) (all_even_early (by omega) ev)
  · intro z zp zx ez
    by_contra unused
    exact zx.not_ge (Nat.find_min' ex ⟨zp,ez,unused⟩)

private theorem fixed_deficit {n X : ℕ} (hn : 5000 < n) (nx : n < X)
    (ev : 2 ∣ X) (miss : X ∉ terms (n-4)) :
    X.primeCounting - (X/3+2*X.sqrt.primeCounting+2).primeCounting ≤
      2*((cutoff X).primeCounting+X.sqrt.primeCounting*chargeCap X) + 2*X.sqrt.primeCounting +
      ((X/3+2*X.sqrt.primeCounting+2).primeCounting-(X/4).primeCounting) + (X-n) := by
  have low := prefix_deficit (by omega) ev miss
  have even := high_even_interval_bound (by omega) ev miss
  have od := odd_bound (by omega) ev miss
  let high := (Finset.range (n-4+1)).filter (fun k => X < value k)
  have split := Finset.card_filter_add_card_filter_not (s := high) (fun k => 2 ∣ value k)
  simp only [high,Finset.filter_filter] at split
  omega
end ShannonCrossings

open ShannonCrossings OMA.S_oeis_a384275

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a384275_R1_H2_R1_H1_R1.H1 := by
  intro n hn comp fixed
  have big : 5000 < n := by
    by_contra! small
    have := (ShannonPrefix.fixed_through_5000 (by omega) small).mp fixed
    omega
  have miss : n ∉ terms (n-4) := by
    have eq : value (n-4+1) = n := by
      rw [← a_add_three,show n-4+1+3 = n by omega,fixed]
    have unused := (step (n-4)).1
    rw [eq] at unused
    exact unused
  have odd : ¬2 ∣ n := fun ev => miss (all_even_early (by omega) ev)
  obtain ⟨X,nx,ev,free,used⟩ := least_even n
  have upper (p : ℕ) (hp : p.Prime) (div : p ∣ n) :
      X-1 ≤ n+2*p*(3*n.sqrt.primeCounting+40) :=
    missing_composite_lag (by omega) odd comp miss hp div (fun z zp zx => used z zp (by omega))
  have deficit := fixed_deficit big nx ev free
  refine ⟨big,odd,X,nx,ev,free,used,?_,upper,deficit,?_⟩
  · intro t w y q hw ow cw mw hq dv cover
    exact missing_composite_lag hw ow cw mw hq dv cover
  · intro huge
    have gap := ShannonEstimate.large_gap (by omega) deficit
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    obtain ⟨size,small⟩ := large_factor huge nx hp.two_le gap (upper _ hp (Nat.minFac_dvd n))
    exact ⟨gap,size,two_primes (by omega) comp small⟩
