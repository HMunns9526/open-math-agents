import OMAReductions.R_oeis_a384275_R1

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

private def verify (guess : ℕ → ℕ → ℕ) (cap cutoff : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, free, _ => (List.range (cutoff+1)).all (fun p => !(free.testBit (2*p)))
  | count+1, n, h, free, older =>
    let shared := headMask cap h
    let candidates := free &&& older &&& shared
    let v := guess n candidates
    decide (0 < v ∧ v ≤ cap) &&
      decide (candidates % (single (v+1)) = single v) &&
      decide (v = n ↔ n = 9) &&
      v.primeFactorsList.all (fun p => (older ||| shared).testBit p || decide (v = 2*p)) &&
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

private theorem prefix_mono {k t x : ℕ} (le : k ≤ t) (mem : x ∈ terms k) : x ∈ terms t := by
  induction t, le using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

private theorem divides_of_shared_prime {p x : ℕ} (hp : p.Prime) (hg : 1 < p.gcd x) : p ∣ x := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p x) with one | eq
  · omega
  · rw [← eq]; exact Nat.gcd_dvd_right _ _

private theorem verify_sound {guess : ℕ → ℕ → ℕ} {cap cutoff count k h free older : ℕ}
    (capCut : 2*cutoff ≤ cap)
    (head : (terms k).headD 0 = h) (positive : 0 < h)
    (fresh : ∀ i ≤ cap, free.testBit i = true ↔ 0 < i ∧ i ∉ terms k)
    (old : ∀ i ≤ cap, older.testBit i = true ↔ ∃ x ∈ (terms k).tail, 1 < i.gcd x)
    (checked : verify guess cap cutoff count (k+4) h free older = true) :
    (∀ n, k+4 ≤ n → n < k+4+count → (a n = n ↔ n = 9)) ∧ IntroductionsFrom cutoff k := by
  induction count generalizing k h free older with
  | zero =>
    refine ⟨by omega,?_⟩
    intro t kt p pc hp never _
    have absent := List.all_eq_true.mp checked p (List.mem_range.mpr (by omega : p < cutoff+1))
    have early : 2*p ∈ terms k := by
      by_contra miss
      have bit := (fresh (2*p) (by omega)).2 ⟨by have := hp.pos; omega,miss⟩
      simp [bit] at absent
    exact False.elim (never _ (prefix_mono kt early) (dvd_mul_left _ _))
  | succ count ih =>
    let shared := headMask cap h
    let z := free &&& older &&& shared
    let v := guess (k+4) z
    change ((((decide (0 < v ∧ v ≤ cap) && decide (z % single (v+1) = single v)) &&
      decide (v = k+4 ↔ k+4 = 9)) &&
      v.primeFactorsList.all (fun p => (older ||| shared).testBit p || decide (v = 2*p))) &&
      verify guess cap cutoff count (k+4+1) v (free ^^^ single v) (older ||| shared)) = true at checked
    simp only [Bool.and_eq_true,decide_eq_true_eq,single_eq] at checked
    obtain ⟨⟨⟨⟨⟨hv,hcap⟩,bits⟩,fixed⟩,introOK⟩,rest⟩ := checked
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
    constructor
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
      · exact later.2 t (by omega) p pc hp never divides


private def unusedSeed (cap : ℕ) := (single (cap+1)-1) ^^^ 23

def prefixCheckWith (guess : ℕ → ℕ → ℕ) (cap cutoff count : ℕ) := verify guess cap cutoff count 4 4 (unusedSeed cap) (headMask cap 2)

theorem certified_prefix {guess : ℕ → ℕ → ℕ} {cap cutoff count : ℕ}
    (capCut : 2*cutoff ≤ cap) (checked : prefixCheckWith guess cap cutoff count = true) :
    (∀ n, 0 < n → n ≤ count+3 → (a n = n ↔ n=1 ∨ n=2 ∨ n=9)) ∧ IntroductionsFrom cutoff 0 := by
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
  have outcome := verify_sound (k := 0) capCut rfl (by decide : 0 < 4) seedFree seedOld checked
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
    a n = n ↔ n=1 ∨ n=2 ∨ n=9 := (certified_prefix (by decide) checked).1 n pos hn

theorem first_double_small : IntroductionsFrom 1140 0 :=
  (certified_prefix (by decide) checked).2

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
