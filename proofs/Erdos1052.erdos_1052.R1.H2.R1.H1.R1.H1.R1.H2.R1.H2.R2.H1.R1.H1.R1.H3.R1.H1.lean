import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

/-!
# The three finite support obstructions for the 773 supplier branch

The frontier estimates, search soundness, and binary seed argument are adapted
from AlfredMelson's PR 65066 at commit 9b780b92d075eb01f98d9cb3904356f14055bd62
and aroth01's PR 42246. The prime graph and path estimates are due to
adammcarter (PR 1834). The particular obligations and restored balance are
from AlfredMelson (PR 65267). These sources belong to the Apache-2.0 licensed
lefttosolve2/open-math-agents project.

The split and preliminary enumeration were also discussed by defvs and drdedge
in board notes 332782 and 333348. For this step Jane-zhou-code adapted the input
context and generated certificates for three starting configurations. The
checks are written for evaluation by the Lean kernel for both exponent parities.
-/

namespace OMA.Supplier773Frontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The cap on successor factors of three, the base primes that can still divide a successor,
and a finite test refuting impossible states. -/
class Cfg where
  cap : ℕ
  keep : ℕ → Bool
  reject : List ℕ → ℕ → Bool

def uniformCfg : Cfg where
  cap := 13
  keep := fun q => q != 398581
  reject := fun X S => S % (3^13) == 0 &&
    !(X.any fun q => q % 3 == 2 && q % 256 == 1 && X.all (fun x => (x+1)%q != 0))

variable [F : Cfg]

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => F.keep c && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if F.keep y && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- Eleven fixed factors of three leave at most two further factors when the total cap is thirteen. -/
def scanCap (S : ℕ) : ℕ :=
  if F.cap = 13 ∧ S % 177147 = 0 then 2 else F.cap

theorem le_scanCap {S j : ℕ} (h : ¬ 3^(F.cap+1) ∣ 3^j*S) : j ≤ scanCap S := by
  by_cases ht : F.cap = 13 ∧ S % 177147 = 0
  · rw [scanCap, if_pos ht]
    have hcap := ht.1
    have hpaid : (3 : ℕ)^11 ∣ S := Nat.dvd_of_mod_eq_zero ht.2
    by_contra hj
    have ha : (3 : ℕ)^3 ∣ 3^j := pow_dvd_pow 3 (by omega)
    rw [hcap] at h
    have hd : (3 : ℕ)^3 * 3^11 ∣ 3^j*S := Nat.mul_dvd_mul ha hpaid
    rw [show (3 : ℕ)^(13+1) = 3^3 * 3^11 by decide] at h
    exact h hd
  · rw [scanCap, if_neg ht]
    by_contra hj
    exact h ((pow_dvd_pow 3 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))).trans (dvd_mul_right _ _))

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range (scanCap S + 1)).filter (fun j => (3 ^ j * S) % 3 ^ (F.cap + 1) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 1594323 * Pi) (1594324 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (M S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (3^(k+1)*S) % M == 0 then remaining M S k else k+1

theorem le_remaining {M S j k : ℕ} (hj : j ≤ k) (h : ¬ M ∣ 3^j*S) :
    j ≤ remaining M S k := by
  induction k with
  | zero => simpa [remaining] using hj
  | succ k ih =>
    unfold remaining
    split
    next hval =>
      have ne : j ≠ k + 1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hval))
      exact ih (by omega)
    next => exact hj

def ledgerLeftA (S : ℕ) : ℕ := remaining (3^(F.cap+1)) S (scanCap S)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  keep : ∀ c p : ℕ, p ∈ P → c ∣ p + 1 → F.keep c = true
  seed : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → F.reject X (succProd X) = false
  led : ¬ 3 ^ (F.cap + 1) ∣ ∏ p ∈ P, (p + 1)
  hm : 512 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : F.keep c = true)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => F.keep c && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (F.keep c && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ (F.cap + 1) ∣ 3 ^ a * s) : 3 ^ (F.cap + 1) ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (C.keep c p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (le_scanCap hled)), ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1594323 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 1594324 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 1594323 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 512 + 1) * 1594324 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 1594323 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (C.keep _ q hqP (hg q).1)
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    exact le_remaining (le_scanCap hledB) hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 512 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
theorem uniform_reject_false {X : List ℕ}
    (h : 3^13 ∣ succProd X →
      ∃ q ∈ X, q % 3 = 2 ∧ q % 256 = 1 ∧ ∀ x ∈ X, ¬q ∣ x+1) :
    uniformCfg.reject X (succProd X) = false := by
  change ((succProd X % (3^13) == 0) && !(X.any fun q =>
    q % 3 == 2 && q % 256 == 1 && X.all (fun x => (x+1)%q != 0))) = false
  by_cases hd : 3^13 ∣ succProd X
  · obtain ⟨q,hq,h3,h256,hc⟩ := h hd
    have ha : (X.any fun r => r % 3 == 2 && r % 256 == 1 && X.all (fun x => (x+1)%r != 0)) = true := by
      refine List.any_eq_true.mpr ⟨q,hq,?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
      exact ⟨⟨h3,h256⟩, fun x hx hx0 => hc x hx (Nat.dvd_of_mod_eq_zero hx0)⟩
    simp [ha]
  · have hz : succProd X % (3^13) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    rw [show (succProd X % (3^13) == 0) = false from beq_eq_false_iff_ne.mpr hz]
    rfl

end OMA.Supplier773Frontier

/-! A saturated ternary ledger forces an unused binary prime. -/
namespace Supplier773BinarySeed

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3 three_dvd_two_pow_add_one)

theorem exponent_cases {m : ℕ} (h2 : m%4≠2) (h4 : m%8≠4) (h16 : m%32≠16)
    (h32 : m%64≠32) (h64 : m%128≠64) (hm : m%2=0) : m%16=8 ∨ 128∣m := by omega

theorem forced {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : m%2=0 → m%16=8 ∨ 128∣m)
    (hfull : 3^13 ∣ ∏p∈P,(p+1)) :
    ∃ q∈P, q%3=2 ∧ q%256=1 ∧ ∀ p∈P, ¬q∣p+1 := by
  have no3 : ¬3∣2^(m+1)*(∏p∈P,p) := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with ht|ht
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow ht)
    · obtain ⟨p,hp,ht⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
      exact h3P ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp ht ▸ hp)
  have ev : m%2=0 := by
    by_contra odd
    have ht := three_dvd_two_pow_add_one (m:=m) (by omega)
    have hbad : 3^13*3 ∣ 3^13*(2^(m+1)*(∏p∈P,p)) := by
      rw [show 3^13*(2^(m+1)*(∏p∈P,p))=2^(m+1)*3^13*(∏p∈P,p) by ring, ←E]
      rw [show (2^m+1)*(1+3^13)*(∏p∈P,(p+1))= (1+3^13)*((∏p∈P,(p+1))*(2^m+1)) by ring]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hfull ht) _
    exact no3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) hbad)
  obtain ⟨_,sin,_,sout,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=13) (by norm_num)) E
  rcases hshape ev with h8|hi
  · have ht : Odd (m/8) := Nat.odd_iff.mpr (by omega)
    have h257 : 257∣2^m+1 := by
      rw [show m=8*(m/8) by omega,pow_mul, ← (by decide : (2:ℕ)^8+1=257)]
      simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^8) 1
    exact ⟨257,sin 257 (by norm_num) (by decide) (by decide) h257,by decide,by decide,
      sout 257 (by norm_num) (by decide) (by decide) h257⟩
  · have mm : (2^m+1)%3=2 := by
      have eq : m=2*(m/2) := by omega
      rw [eq,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨q,hq,hb,hmod⟩ := exists_prime_mod3 _ mm
    have hq2 : q≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hb)
    have hn3 : q∉({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨t,ht⟩ := hi
    have zz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr hb
    push_cast at zz
    have hz : ((2:ZMod q)^t)^(2^7) = -1 := by
      rw [←pow_mul,show t*2^7=m by omega]; exact eq_neg_of_add_eq_zero_left zz
    have dv : 256∣q-1 := dyadic_order hq2 hz
    have hpos := hq.two_le
    exact ⟨q,sin q hq hq2 hn3 hb,hmod,by omega,sout q hq hq2 hn3 hb⟩

theorem state {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : m%2=0 → m%16=8 ∨ 128∣m) (hcap : ¬3^14 ∣ ∏p∈P,(p+1))
    (X : List ℕ) (hX : ∀q∈X,q∈P) (hn : X.Nodup)
    (hfull : 3^13 ∣ (X.map (fun p => p+1)).prod) :
    ∃ q∈X, q%3=2 ∧ q%256=1 ∧ ∀ p∈X, ¬q∣p+1 := by
  have sub : X.toFinset ⊆ P := fun q h => hX q (List.mem_toFinset.mp h)
  have hpart : 3^13 ∣ ∏p∈X.toFinset,(p+1) := by
    rw [List.prod_toFinset (fun p : ℕ => p+1) hn]; exact hfull
  have htotal := hpart.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ => p+1) sub)
  obtain ⟨q,hq,hr3,hr256,unused⟩ := forced hm hP h3P E hshape htotal
  have hx : q∈X := by
    by_contra hout
    have hrest : 3∣∏p∈P\X.toFinset,(p+1) := (show 3∣q+1 by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => p+1)
        (Finset.mem_sdiff.mpr ⟨hq,fun h => hout (List.mem_toFinset.mp h)⟩))
    apply hcap
    rw [← Finset.prod_sdiff sub, show (3:ℕ)^14=3*3^13 by decide]
    exact Nat.mul_dvd_mul hrest hpart
  exact ⟨q,hx,hr3,hr256,fun p hp => unused p (hX p hp)⟩

end Supplier773BinarySeed

namespace OMA.Supplier773Frontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
section
local instance : Cfg := uniformCfg

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem makeCtx (m : ℕ) (P : Finset ℕ) (hm : 512 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏ p ∈ P,(p+1))=2^(m+1)*3^13*(∏ p ∈ P,p))
    (hshape : m%2=0 → m%16=8 ∨ 128∣m) : Ctx P m := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) Nat.prime_three) E
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 14 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      rw [show 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p by ring]
      exact h1
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3:ℕ)^13) h2
    rcases Nat.prime_three.dvd_mul.mp h3 with h4 | h4
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h4)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h4
      exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd) ▸ hp)
  exact
    { hP := hP
      E := E
      s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
      s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
      s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
      keep := by
        intro c p hp hd
        change (c != 398581) = true
        apply bne_iff_ne.mpr
        rintro rfl
        exact S8 398581 (by norm_num) (by decide) (by decide) (by decide) p hp hd
      seed := fun X hX hN => uniform_reject_false (Supplier773BinarySeed.state (by omega) hP h3P E
        hshape hled X hX hN)
      led := hled
      hm := hm }

end
end OMA.Supplier773Frontier
namespace OMA.Supplier773Frontier
section

variable [K : Cfg]

/-- In each window a child treats its prime as the least support member missing
from the prefix. The empty-window branch keeps the prefix and moves the floor. -/
def multi (holes : List (List ℕ × ℕ)) (Y : List ℕ) :
    ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, X, N, O, S, Pi =>
    K.reject X S || upOkA Pi S || lowOkA O S Pi N ||
      holes.any (fun h => h.1 == X && h.2 == N) ||
      ((candsA O S N).all (fun q =>
        dead X Y q || lowOkA O S Pi q ||
          multi holes Y f (q :: X) (q+1) (opensCons q X O) ((q+1)*S) (q*Pi)) &&
        multi holes Y f X (2*N-1) O S Pi)

theorem multi_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False) :
    ∀ f X N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      multi holes Y f X N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, chk, _ => by simp [multi] at chk
  | f+1, X, N, O, S, Pi, hO, hS, hPi, chk, h => by
    classical
    subst hO hS hPi
    unfold multi at chk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at chk
    rcases chk with (((hf|hu)|hl)|hhole)|both
    · exact Bool.noConfusion ((C.seed X h.1 h.2.1).symm.trans hf)
    · exact up_kill C h hu
    · exact low_kill C h hl
    · rw [List.any_eq_true] at hhole
      obtain ⟨⟨x,n⟩, hm, he⟩ := hhole
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hh _ _ hm h
    rw [Bool.and_eq_true] at both
    by_cases noMissing : ∀ p ∈ P, p < 2*N-1 → p ∈ X
    · exact multi_sound C holes Y hh f X (2*N-1) _ _ _ rfl rfl rfl both.2
        ⟨h.1,h.2.1,h.2.2.1,noMissing⟩
    push Not at noMissing
    obtain ⟨w,hwP,hwLess,hwX⟩ := noMissing
    have existsMissing : ∃ q : ℕ, q ∈ P ∧ q ∉ X := ⟨w,hwP,hwX⟩
    let q := Nat.find existsMissing
    have spec : q ∈ P ∧ q ∉ X := Nat.find_spec existsMissing
    have minimal : ∀ p ∈ P, p ∉ X → q ≤ p := fun p hp hx =>
      Nat.find_min' existsMissing (show p ∈ P ∧ p ∉ X from ⟨hp,hx⟩)
    have hqFloor : ¬ q < N := fun lt => spec.2 (h.2.2.2 _ spec.1 lt)
    have hqw := minimal w hwP hwX
    have hqSt : St P X Y q := by
      refine ⟨h.1,h.2.1,h.2.2.1,fun p hp hlt => ?_⟩
      by_contra hn
      exact (Nat.not_le_of_lt hlt) (minimal p hp hn)
    obtain ⟨mCand,live⟩ := cand_mem C h spec.1 hqFloor (by omega) spec.2
    have hcase := List.all_eq_true.mp both.1 q mCand
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
    rcases hcase with (no|low)|next
    · simp [live] at no
    · exact low_kill C hqSt low
    · have hi := incl hqSt spec.1 spec.2
      refine multi_sound C holes Y hh f (q::X) (q+1) _ _ _ (opens_cons q X).symm
        rfl rfl next ⟨hi.1,hi.2.1,hi.2.2.1,fun p hp hlt => ?_⟩
      by_cases he : p=q
      · simp [he]
      · exact List.mem_cons_of_mem _ (hqSt.2.2.2 p hp (by omega))

theorem multi_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X : List ℕ) (N : ℕ)
    (chk : multi holes Y f X N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  multi_sound C holes Y hh f X N _ _ _ rfl rfl rfl chk


end

end OMA.Supplier773Frontier
namespace OMA.Supplier773Frontier

namespace Side1

local instance : Cfg := uniformCfg

def forbidden : List ℕ := [3,31,257]

def x0 : List ℕ := [197887,27127,3391,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x0 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x0 197888 (by decide +kernel)

def x1 : List ℕ := [197887,131071,8191,5087,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x1 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x1 197888 (by decide +kernel)

def x2 : List ℕ := [8191,5087,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x2 forbidden 8192 → False :=
  multi_chunk C [(x1,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d1 C
    ) 128 x2 8192 (by decide +kernel)

def x3 : List ℕ := [6945541,3472771,524287,197887,131071,35227,16381,8807,8191,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x3 forbidden 6945542 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x3 6945542 (by decide +kernel)

def x4 : List ℕ := [524287,197887,131071,35227,16381,8807,8191,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x4 forbidden 524288 → False :=
  multi_chunk C [(x3,6945542)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d3 C
    ) 128 x4 524288 (by decide +kernel)

def x5 : List ℕ := [35227,16381,8807,8191,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x5 forbidden 35228 → False :=
  multi_chunk C [(x4,524288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d4 C
    ) 128 x5 35228 (by decide +kernel)

def x6 : List ℕ := [11743,8191,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x6 forbidden 11744 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x6 11744 (by decide +kernel)

def x7 : List ℕ := [786271,524287,262111,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x7 forbidden 786272 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x7 786272 (by decide +kernel)

def x8 : List ℕ := [262111,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x8 forbidden 524223 → False :=
  multi_chunk C [(x7,786272)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d7 C
    ) 128 x8 524223 (by decide +kernel)

def x9 : List ℕ := [524287,197887,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x9 forbidden 524288 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x9 524288 (by decide +kernel)

def x10 : List ℕ := [786271,197887,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x10 forbidden 786272 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x10 786272 (by decide +kernel)

def x11 : List ℕ := [1048573,745741,524287,372871,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x11 forbidden 1048574 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x11 1048574 (by decide +kernel)

def x12 : List ℕ := [745741,524287,372871,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x12 forbidden 745742 → False :=
  multi_chunk C [(x11,1048574)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d11 C
    ) 128 x12 745742 (by decide +kernel)

def x13 : List ℕ := [524287,372871,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x13 forbidden 524288 → False :=
  multi_chunk C [(x12,745742)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d12 C
    ) 128 x13 524288 (by decide +kernel)

def x14 : List ℕ := [131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x14 forbidden 524285 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x14 524285 (by decide +kernel)

def x15 : List ℕ := [131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x15 forbidden 262143 → False :=
  multi_chunk C [(x14,524285),(x13,524288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d14 C
    · exact d13 C
    ) 128 x15 262143 (by decide +kernel)

def x16 : List ℕ := [262111,131071,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d16 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x16 forbidden 262112 → False :=
  multi_chunk C [(x8,524223)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d8 C
    ) 128 x16 262112 (by decide +kernel)

def x17 : List ℕ := [262111,197887,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d17 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17 forbidden 262112 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x17 262112 (by decide +kernel)

def x18 : List ℕ := [197887,24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d18 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x18 forbidden 197888 → False :=
  multi_chunk C [(x17,262112)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d17 C
    ) 128 x18 197888 (by decide +kernel)

def x19 : List ℕ := [24571,8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d19 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x19 forbidden 196569 → False :=
  multi_chunk C [(x18,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d18 C
    ) 128 x19 196569 (by decide +kernel)

def x20 : List ℕ := [8191,6143,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x20 forbidden 8192 → False :=
  multi_chunk C [(x19,196569),(x15,262143),(x16,262112),(x9,524288),(x10,786272)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d19 C
    · exact d15 C
    · exact d16 C
    · exact d9 C
    · exact d10 C
    ) 128 x20 8192 (by decide +kernel)

def x21 : List ℕ := [8191,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d21 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x21 forbidden 8192 → False :=
  multi_chunk C [(x6,11744),(x5,35228)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d6 C
    · exact d5 C
    ) 128 x21 8192 (by decide +kernel)

def x22 : List ℕ := [3391,367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d22 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22 forbidden 3392 → False :=
  multi_chunk C [(x0,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d0 C
    ) 128 x22 3392 (by decide +kernel)

def x23 : List ℕ := [367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d23 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x23 forbidden 5873 → False :=
  multi_chunk C [(x21,8192),(x20,8192)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d21 C
    · exact d20 C
    ) 128 x23 5873 (by decide +kernel)

def x24 : List ℕ := [2991103,1568767,1048573,524287,131071,6781,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d24 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x24 forbidden 2991104 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x24 2991104 (by decide +kernel)

def x25 : List ℕ := [1048573,524287,131071,6781,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d25 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x25 forbidden 1048574 → False :=
  multi_chunk C [(x24,2991104)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d24 C
    ) 128 x25 1048574 (by decide +kernel)

def x26 : List ℕ := [524287,131071,6781,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d26 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x26 forbidden 524288 → False :=
  multi_chunk C [(x25,1048574)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d25 C
    ) 128 x26 524288 (by decide +kernel)

def x27 : List ℕ := [216991,6781,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d27 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x27 forbidden 216992 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x27 216992 (by decide +kernel)

def x28 : List ℕ := [197887,6781,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d28 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x28 197888 (by decide +kernel)

def x29 : List ℕ := [202637311,33554167,4194271,1736191,524287,524221,262111,131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d29 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x29 forbidden 202637312 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x29 202637312 (by decide +kernel)

def x30 : List ℕ := [524287,524221,262111,131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d30 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x30 forbidden 524288 → False :=
  multi_chunk C [(x29,202637312)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d29 C
    ) 128 x30 524288 (by decide +kernel)

def x31 : List ℕ := [111116287,67108351,16777183,2096893,1048447,524287,197887,131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d31 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x31 forbidden 111116288 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x31 111116288 (by decide +kernel)

def x32 : List ℕ := [67108351,16777183,2096893,1048447,524287,197887,131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d32 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x32 forbidden 67108352 → False :=
  multi_chunk C [(x31,111116288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d31 C
    ) 128 x32 67108352 (by decide +kernel)

def x33 : List ℕ := [23928577,2096893,1048447,524287,197887,131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d33 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x33 forbidden 23928578 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x33 23928578 (by decide +kernel)

def x34 : List ℕ := [1048447,524287,197887,131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d34 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x34 forbidden 1048448 → False :=
  multi_chunk C [(x33,23928578),(x32,67108352)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d33 C
    · exact d32 C
    ) 128 x34 1048448 (by decide +kernel)

def x35 : List ℕ := [131071,98047,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d35 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x35 forbidden 131072 → False :=
  multi_chunk C [(x34,1048448),(x30,524288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d34 C
    · exact d30 C
    ) 128 x35 131072 (by decide +kernel)

def x36 : List ℕ := [131071,94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d36 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x36 forbidden 131072 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x36 131072 (by decide +kernel)

def x37 : List ℕ := [98047,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d37 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x37 forbidden 98048 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x37 98048 (by decide +kernel)

def x38 : List ℕ := [94207,8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d38 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x38 forbidden 94208 → False :=
  multi_chunk C [(x36,131072),(x35,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d36 C
    · exact d35 C
    ) 128 x38 94208 (by decide +kernel)

def x39 : List ℕ := [8191,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d39 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x39 forbidden 8192 → False :=
  multi_chunk C [(x37,98048),(x38,94208)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d37 C
    · exact d38 C
    ) 128 x39 8192 (by decide +kernel)

def x40 : List ℕ := [6781,3391,383,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d40 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x40 forbidden 6782 → False :=
  multi_chunk C [(x27,216992),(x28,197888),(x26,524288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d27 C
    · exact d28 C
    · exact d26 C
    ) 128 x40 6782 (by decide +kernel)

def x41 : List ℕ := [367,127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d41 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x41 forbidden 368 → False :=
  multi_chunk C [(x22,3392),(x23,5873),(x2,8192)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22 C
    · exact d23 C
    · exact d2 C
    ) 128 x41 368 (by decide +kernel)

def x42 : List ℕ := [3135487,652411,524287,131071,16381,8191,1531,383,367,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d42 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x42 forbidden 3135488 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x42 3135488 (by decide +kernel)

def x43 : List ℕ := [1048573,524287,131071,16381,8191,1531,383,367,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d43 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x43 forbidden 1048574 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x43 1048574 (by decide +kernel)

def x44 : List ℕ := [131071,16381,8191,1531,383,367,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d44 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x44 forbidden 131072 → False :=
  multi_chunk C [(x43,1048574),(x42,3135488)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d43 C
    · exact d42 C
    ) 128 x44 131072 (by decide +kernel)

def x45 : List ℕ := [383,367,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d45 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x45 forbidden 384 → False :=
  multi_chunk C [(x44,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d44 C
    ) 128 x45 384 (by decide +kernel)

def x46 : List ℕ := [53887,6121,3061,1531,421,383,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d46 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x46 forbidden 53888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x46 53888 (by decide +kernel)

def x47 : List ℕ := [197887,131071,53887,16381,8191,3061,1531,421,383,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d47 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x47 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x47 197888 (by decide +kernel)

def x48 : List ℕ := [16381,8191,3061,1531,421,383,211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d48 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x48 forbidden 16382 → False :=
  multi_chunk C [(x47,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d47 C
    ) 128 x48 16382 (by decide +kernel)

def x49 : List ℕ := [211,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d49 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x49 forbidden 212 → False :=
  multi_chunk C [(x48,16382),(x46,53888),(x45,384)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d48 C
    · exact d46 C
    · exact d45 C
    ) 128 x49 212 (by decide +kernel)

def x50 : List ℕ := [127,23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d50 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x50 forbidden 128 → False :=
  multi_chunk C [(x41,368),(x40,6782),(x39,8192)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d41 C
    · exact d40 C
    · exact d39 C
    ) 128 x50 128 (by decide +kernel)

def x51 : List ℕ := [23,53,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d51 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x51 forbidden 3 → False :=
  multi_chunk C [(x50,128),(x49,212)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d50 C
    · exact d49 C
    ) 128 x51 3 (by decide +kernel)

end Side1

theorem cut1 {P : Finset ℕ} {m : ℕ} (C : @Ctx uniformCfg P m) :
    St P [23,53,398581,773,617,103,43,19,17,13,11,7,5] [3,31,257] 3 → False := Side1.d51 C

namespace Side2

local instance : Cfg := uniformCfg

def forbidden : List ℕ := [3,23,47,61,257]

def x0 : List ℕ := [421,383,211,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x0 forbidden 843 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x0 843 (by decide +kernel)

def x1 : List ℕ := [131071,107773,53887,16381,8191,761,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x1 forbidden 131072 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x1 131072 (by decide +kernel)

def x2 : List ℕ := [33554167,16777183,4194271,524287,131071,107773,63487,53887,16381,8191,761,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x2 forbidden 33554168 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x2 33554168 (by decide +kernel)

def x3 : List ℕ := [524287,131071,107773,63487,53887,16381,8191,761,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x3 forbidden 524288 → False :=
  multi_chunk C [(x2,33554168)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d2 C
    ) 128 x3 524288 (by decide +kernel)

def x4 : List ℕ := [63487,53887,16381,8191,761,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x4 forbidden 126975 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x4 126975 (by decide +kernel)

def x5 : List ℕ := [53887,16381,8191,761,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x5 forbidden 107775 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x5 107775 (by decide +kernel)

def x6 : List ℕ := [16381,8191,761,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x6 forbidden 16382 → False :=
  multi_chunk C [(x5,107775),(x1,131072),(x4,126975),(x3,524288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d5 C
    · exact d1 C
    · exact d4 C
    · exact d3 C
    ) 128 x6 16382 (by decide +kernel)

def x7 : List ℕ := [1724413,862207,524287,197887,190207,131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x7 forbidden 27590609 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x7 27590609 (by decide +kernel)

def x8 : List ℕ := [1724413,862207,524287,197887,190207,131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x8 forbidden 1724414 → False :=
  multi_chunk C [(x7,27590609)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d7 C
    ) 128 x8 1724414 (by decide +kernel)

def x9 : List ℕ := [197887,190207,131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x9 forbidden 395775 → False :=
  multi_chunk C [(x8,1724414)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d8 C
    ) 128 x9 395775 (by decide +kernel)

def x10 : List ℕ := [1724413,1048573,862207,776221,524287,388111,190207,131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x10 forbidden 1724414 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x10 1724414 (by decide +kernel)

def x11 : List ℕ := [190207,131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x11 forbidden 380415 → False :=
  multi_chunk C [(x10,1724414)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d10 C
    ) 128 x11 380415 (by decide +kernel)

def x12 : List ℕ := [197887,131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x12 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x12 197888 (by decide +kernel)

def x13 : List ℕ := [131071,16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x13 forbidden 131072 → False :=
  multi_chunk C [(x12,197888),(x11,380415),(x9,395775)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d12 C
    · exact d11 C
    · exact d9 C
    ) 128 x13 131072 (by decide +kernel)

def x14 : List ℕ := [16381,8191,743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x14 forbidden 65525 → False :=
  multi_chunk C [(x13,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d13 C
    ) 128 x14 65525 (by decide +kernel)

def x15 : List ℕ := [202637311,12580093,6290047,4194271,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x15 forbidden 202637312 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x15 202637312 (by decide +kernel)

def x16 : List ℕ := [12580093,6290047,4194271,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d16 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x16 forbidden 201281489 → False :=
  multi_chunk C [(x15,202637312)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d15 C
    ) 128 x16 201281489 (by decide +kernel)

def x17 : List ℕ := [33554167,20827711,6290047,4194271,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d17 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17 forbidden 33554168 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x17 33554168 (by decide +kernel)

def x18 : List ℕ := [33548287,6290047,4194271,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d18 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x18 forbidden 33548288 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x18 33548288 (by decide +kernel)

def x19 : List ℕ := [6290047,4194271,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d19 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x19 forbidden 12580095 → False :=
  multi_chunk C [(x18,33548288),(x17,33554168)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d18 C
    · exact d17 C
    ) 128 x19 12580095 (by decide +kernel)

def x20 : List ℕ := [6290047,3448831,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x20 forbidden 50320377 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x20 50320377 (by decide +kernel)

def x21 : List ℕ := [131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d21 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x21 forbidden 4194273 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x21 4194273 (by decide +kernel)

def x22 : List ℕ := [3448831,131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d22 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22 forbidden 3448832 → False :=
  multi_chunk C [(x20,50320377)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d20 C
    ) 128 x22 3448832 (by decide +kernel)

def x23 : List ℕ := [776221,524287,388111,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d23 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x23 forbidden 776222 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x23 776222 (by decide +kernel)

def x24 : List ℕ := [33548287,6290047,1048573,524287,197887,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d24 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x24 forbidden 134193149 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x24 134193149 (by decide +kernel)

def x25 : List ℕ := [33548287,6290047,1048573,524287,197887,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d25 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x25 forbidden 67096575 → False :=
  multi_chunk C [(x24,134193149)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d24 C
    ) 128 x25 67096575 (by decide +kernel)

def x26 : List ℕ := [2013457,1572511,524287,197887,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d26 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x26 forbidden 2013458 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x26 2013458 (by decide +kernel)

def x27 : List ℕ := [1048573,524287,197887,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d27 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x27 forbidden 1048574 → False :=
  multi_chunk C [(x25,67096575)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d25 C
    ) 128 x27 1048574 (by decide +kernel)

def x28 : List ℕ := [524287,197887,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d28 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28 forbidden 524288 → False :=
  multi_chunk C [(x27,1048574),(x26,2013458)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d27 C
    · exact d26 C
    ) 128 x28 524288 (by decide +kernel)

def x29 : List ℕ := [197887,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d29 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x29 forbidden 197888 → False :=
  multi_chunk C [(x28,524288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d28 C
    ) 128 x29 197888 (by decide +kernel)

def x30 : List ℕ := [388111,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d30 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x30 forbidden 388112 → False :=
  multi_chunk C [(x23,776222)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d23 C
    ) 128 x30 388112 (by decide +kernel)

def x31 : List ℕ := [131071,49141,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d31 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x31 forbidden 131072 → False :=
  multi_chunk C [(x21,4194273),(x22,3448832),(x19,12580095),(x16,201281489)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d21 C
    · exact d22 C
    · exact d19 C
    · exact d16 C
    ) 128 x31 131072 (by decide +kernel)

def x32 : List ℕ := [33554167,33548287,16777183,4194271,524287,131071,53887,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d32 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x32 forbidden 134216669 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x32 134216669 (by decide +kernel)

def x33 : List ℕ := [33548287,16777183,4194271,524287,131071,53887,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d33 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x33 forbidden 33548288 → False :=
  multi_chunk C [(x32,134216669)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d32 C
    ) 128 x33 33548288 (by decide +kernel)

def x34 : List ℕ := [4194271,524287,131071,53887,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d34 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x34 forbidden 4194272 → False :=
  multi_chunk C [(x33,33548288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d33 C
    ) 128 x34 4194272 (by decide +kernel)

def x35 : List ℕ := [131071,53887,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d35 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x35 forbidden 131072 → False :=
  multi_chunk C [(x34,4194272)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d34 C
    ) 128 x35 131072 (by decide +kernel)

def x36 : List ℕ := [53887,24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d36 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x36 forbidden 53888 → False :=
  multi_chunk C [(x35,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d35 C
    ) 128 x36 53888 (by decide +kernel)

def x37 : List ℕ := [24571,16381,8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d37 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x37 forbidden 49143 → False :=
  multi_chunk C [(x36,53888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d36 C
    ) 128 x37 49143 (by decide +kernel)

def x38 : List ℕ := [8191,7927,6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d38 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x38 forbidden 16383 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x38 16383 (by decide +kernel)

def x39 : List ℕ := [33548287,4194271,2013457,524287,293311,131071,16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d39 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x39 forbidden 33548288 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x39 33548288 (by decide +kernel)

def x40 : List ℕ := [4194271,2013457,524287,293311,131071,16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d40 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x40 forbidden 4194272 → False :=
  multi_chunk C [(x39,33548288)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d39 C
    ) 128 x40 4194272 (by decide +kernel)

def x41 : List ℕ := [2013457,524287,293311,131071,16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d41 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x41 forbidden 2013458 → False :=
  multi_chunk C [(x40,4194272)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d40 C
    ) 128 x41 2013458 (by decide +kernel)

def x42 : List ℕ := [293311,131071,16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d42 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x42 forbidden 293312 → False :=
  multi_chunk C [(x41,2013458)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d41 C
    ) 128 x42 293312 (by decide +kernel)

def x43 : List ℕ := [197887,131071,16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d43 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x43 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x43 197888 (by decide +kernel)

def x44 : List ℕ := [131071,16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d44 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x44 forbidden 131072 → False :=
  multi_chunk C [(x43,197888),(x42,293312)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d43 C
    · exact d42 C
    ) 128 x44 131072 (by decide +kernel)

def x45 : List ℕ := [16381,8191,7927,4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d45 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x45 forbidden 16382 → False :=
  multi_chunk C [(x44,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d44 C
    ) 128 x45 16382 (by decide +kernel)

def x46 : List ℕ := [3104887,524287,388111,296767,131071,16381,8191,7927,4637,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d46 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x46 forbidden 3104888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x46 3104888 (by decide +kernel)

def x47 : List ℕ := [388111,296767,131071,16381,8191,7927,4637,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d47 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x47 forbidden 388112 → False :=
  multi_chunk C [(x46,3104888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d46 C
    ) 128 x47 388112 (by decide +kernel)

def x48 : List ℕ := [296767,131071,16381,8191,7927,4637,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d48 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x48 forbidden 296768 → False :=
  multi_chunk C [(x47,388112)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d47 C
    ) 128 x48 296768 (by decide +kernel)

def x49 : List ℕ := [131071,16381,8191,7927,4637,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d49 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x49 forbidden 131072 → False :=
  multi_chunk C [(x48,296768)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d48 C
    ) 128 x49 131072 (by decide +kernel)

def x50 : List ℕ := [4583,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d50 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x50 forbidden 4584 → False :=
  multi_chunk C [(x45,16382)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d45 C
    ) 128 x50 4584 (by decide +kernel)

def x51 : List ℕ := [6143,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d51 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x51 forbidden 6144 → False :=
  multi_chunk C [(x38,16383),(x37,49143),(x31,131072),(x29,197888),(x30,388112)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d38 C
    · exact d37 C
    · exact d31 C
    · exact d29 C
    · exact d30 C
    ) 128 x51 6144 (by decide +kernel)

def x52 : List ℕ := [4637,991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d52 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x52 forbidden 4638 → False :=
  multi_chunk C [(x49,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d49 C
    ) 128 x52 4638 (by decide +kernel)

def x53 : List ℕ := [991,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d53 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x53 forbidden 992 → False :=
  multi_chunk C [(x50,4584),(x51,6144),(x52,4638)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d50 C
    · exact d51 C
    · exact d52 C
    ) 128 x53 992 (by decide +kernel)

def x54 : List ℕ := [743,421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d54 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x54 forbidden 744 → False :=
  multi_chunk C [(x14,65525)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d14 C
    ) 128 x54 744 (by decide +kernel)

def x55 : List ℕ := [131071,63487,53593,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d55 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x55 forbidden 131072 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x55 131072 (by decide +kernel)

def x56 : List ℕ := [197887,131071,53593,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d56 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x56 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x56 197888 (by decide +kernel)

def x57 : List ℕ := [131071,53593,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d57 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x57 forbidden 131072 → False :=
  multi_chunk C [(x56,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d56 C
    ) 128 x57 131072 (by decide +kernel)

def x58 : List ℕ := [53593,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d58 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x58 forbidden 107187 → False :=
  multi_chunk C [(x57,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d57 C
    ) 128 x58 107187 (by decide +kernel)

def x59 : List ℕ := [197887,131071,63487,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d59 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x59 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x59 197888 (by decide +kernel)

def x60 : List ℕ := [131071,63487,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d60 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x60 forbidden 131072 → False :=
  multi_chunk C [(x59,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d59 C
    ) 128 x60 131072 (by decide +kernel)

def x61 : List ℕ := [197887,131071,8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d61 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x61 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x61 197888 (by decide +kernel)

def x62 : List ℕ := [8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d62 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x62 forbidden 65529 → False :=
  multi_chunk C [(x61,197888)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d61 C
    ) 128 x62 65529 (by decide +kernel)

def x63 : List ℕ := [24481,12241,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d63 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x63 forbidden 24482 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x63 24482 (by decide +kernel)

def x64 : List ℕ := [8191,6121,3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d64 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x64 forbidden 8192 → False :=
  multi_chunk C [(x62,65529),(x58,107187),(x55,131072),(x60,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d62 C
    · exact d58 C
    · exact d55 C
    · exact d60 C
    ) 128 x64 8192 (by decide +kernel)

def x65 : List ℕ := [3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d65 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x65 forbidden 6123 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x65 6123 (by decide +kernel)

def x66 : List ℕ := [3061,1531,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d66 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x66 forbidden 3062 → False :=
  multi_chunk C [(x65,6123),(x64,8192),(x63,24482)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d65 C
    · exact d64 C
    · exact d63 C
    ) 128 x66 3062 (by decide +kernel)

def x67 : List ℕ := [991,383,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d67 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x67 forbidden 992 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x67 992 (by decide +kernel)

def x68 : List ℕ := [421,211,191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d68 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x68 forbidden 422 → False :=
  multi_chunk C [(x54,744),(x53,992),(x6,16382)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d54 C
    · exact d53 C
    · exact d6 C
    ) 128 x68 422 (by decide +kernel)

def x69 : List ℕ := [191,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d69 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x69 forbidden 192 → False :=
  multi_chunk C [(x68,422),(x67,992),(x66,3062)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d68 C
    · exact d67 C
    · exact d66 C
    ) 128 x69 192 (by decide +kernel)

def x70 : List ℕ := [211,127,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d70 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x70 forbidden 212 → False :=
  multi_chunk C [(x0,843)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d0 C
    ) 128 x70 212 (by decide +kernel)

def x71 : List ℕ := [71,53,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d71 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x71 forbidden 72 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x71 72 (by decide +kernel)

def x72 : List ℕ := [71,31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d72 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x72 forbidden 72 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x72 72 (by decide +kernel)

def x73 : List ℕ := [31,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d73 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x73 forbidden 3 → False :=
  multi_chunk C [(x71,72),(x69,192),(x70,212),(x72,72)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d71 C
    · exact d69 C
    · exact d70 C
    · exact d72 C
    ) 128 x73 3 (by decide +kernel)

end Side2

theorem cut2 {P : Finset ℕ} {m : ℕ} (C : @Ctx uniformCfg P m) :
    St P [31,398581,773,617,103,43,19,17,13,11,7,5] [3,23,47,61,257] 3 → False := Side2.d73 C

namespace Side3

local instance : Cfg := uniformCfg

def forbidden : List ℕ := [3,23,47,53,71,257]

def x0 : List ℕ := [191,127,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x0 forbidden 192 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x0 192 (by decide +kernel)

def x1 : List ℕ := [67108351,33548287,7995391,1048573,524287,388111,131071,41023,16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x1 forbidden 67108352 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x1 67108352 (by decide +kernel)

def x2 : List ℕ := [15990781,7995391,1048573,524287,388111,131071,41023,16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x2 forbidden 15990782 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x2 15990782 (by decide +kernel)

def x3 : List ℕ := [524287,388111,131071,41023,16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x3 forbidden 1048575 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x3 1048575 (by decide +kernel)

def x4 : List ℕ := [388111,131071,41023,16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x4 forbidden 388112 → False :=
  multi_chunk C [(x3,1048575),(x2,15990782),(x1,67108352)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d3 C
    · exact d2 C
    · exact d1 C
    ) 128 x4 388112 (by decide +kernel)

def x5 : List ℕ := [131071,41023,16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x5 forbidden 131072 → False :=
  multi_chunk C [(x4,388112)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d4 C
    ) 128 x5 131072 (by decide +kernel)

def x6 : List ℕ := [16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x6 forbidden 32763 → False :=
  multi_chunk C [(x5,131072)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d5 C
    ) 128 x6 32763 (by decide +kernel)

def x7 : List ℕ := [41023,15493,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x7 forbidden 41024 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x7 41024 (by decide +kernel)

def x8 : List ℕ := [16381,8191,641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x8 forbidden 16382 → False :=
  multi_chunk C [(x6,32763)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d6 C
    ) 128 x8 16382 (by decide +kernel)

def x9 : List ℕ := [641,191,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x9 forbidden 642 → False :=
  multi_chunk C [(x8,16382),(x7,41024)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d8 C
    · exact d7 C
    ) 128 x9 642 (by decide +kernel)

def x10 : List ℕ := [131071,8191,1531,641,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x10 forbidden 131072 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x10 131072 (by decide +kernel)

def x11 : List ℕ := [197887,8191,1531,641,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x11 forbidden 197888 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x11 197888 (by decide +kernel)

def x12 : List ℕ := [262111,8191,1531,641,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x12 forbidden 262112 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x12 262112 (by decide +kernel)

def x13 : List ℕ := [8191,1531,641,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x13 forbidden 8192 → False :=
  multi_chunk C [(x10,131072),(x11,197888),(x12,262112)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d10 C
    · exact d11 C
    · exact d12 C
    ) 128 x13 8192 (by decide +kernel)

def x14 : List ℕ := [56098687,24948607,524287,438271,194911,24481,16381,15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x14 forbidden 56098688 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x14 56098688 (by decide +kernel)

def x15 : List ℕ := [14024671,524287,438271,197887,24481,16381,15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x15 forbidden 14024672 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x15 14024672 (by decide +kernel)

def x16 : List ℕ := [438271,197887,24481,16381,15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d16 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x16 forbidden 438272 → False :=
  multi_chunk C [(x15,14024672)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d15 C
    ) 128 x16 438272 (by decide +kernel)

def x17 : List ℕ := [194911,24481,16381,15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d17 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17 forbidden 194912 → False :=
  multi_chunk C [(x14,56098688)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d14 C
    ) 128 x17 194912 (by decide +kernel)

def x18 : List ℕ := [97927,16381,15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d18 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x18 forbidden 97928 → False :=
  multi_chunk C [] forbidden (fun _ _ h => absurd h List.not_mem_nil) 128 x18 97928 (by decide +kernel)

def x19 : List ℕ := [16381,15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d19 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x19 forbidden 32763 → False :=
  multi_chunk C [(x18,97928)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d18 C
    ) 128 x19 32763 (by decide +kernel)

def x20 : List ℕ := [15583,12241,8191,6121,6091,3061,1531,1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x20 forbidden 15584 → False :=
  multi_chunk C [(x19,32763),(x17,194912),(x16,438272)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d19 C
    · exact d17 C
    · exact d16 C
    ) 128 x20 15584 (by decide +kernel)

def x21 : List ℕ := [1523,487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d21 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x21 forbidden 1524 → False :=
  multi_chunk C [(x20,15584)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d20 C
    ) 128 x21 1524 (by decide +kernel)

def x22 : List ℕ := [487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d22 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22 forbidden 975 → False :=
  multi_chunk C [(x21,1524)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d21 C
    ) 128 x22 975 (by decide +kernel)

def x23 : List ℕ := [487,383,127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d23 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x23 forbidden 488 → False :=
  multi_chunk C [(x22,975),(x13,8192)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22 C
    · exact d13 C
    ) 128 x23 488 (by decide +kernel)

def x24 : List ℕ := [127,107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d24 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x24 forbidden 255 → False :=
  multi_chunk C [(x23,488)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    · exact d23 C
    ) 128 x24 255 (by decide +kernel)

def x25 : List ℕ := [107,31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d25 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x25 forbidden 108 → False :=
  multi_chunk C [(x24,255),(x9,642)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d24 C
    · exact d9 C
    ) 128 x25 108 (by decide +kernel)

def x26 : List ℕ := [31,61,398581,773,617,103,43,19,17,13,11,7,5]
set_option maxHeartbeats 0 in
theorem d26 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x26 forbidden 3 → False :=
  multi_chunk C [(x25,108),(x0,192)] forbidden (by
    intro A B h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d25 C
    · exact d0 C
    ) 128 x26 3 (by decide +kernel)

end Side3

theorem cut3 {P : Finset ℕ} {m : ℕ} (C : @Ctx uniformCfg P m) :
    St P [31,61,398581,773,617,103,43,19,17,13,11,7,5] [3,23,47,53,71,257] 3 → False := Side3.d26 C

end OMA.Supplier773Frontier
open OMA.Supplier773Frontier

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  classical
  intro a P ha hP required h3 h257 phase balance sides
  have shape : a % 2 = 0 → a % 16 = 8 ∨ 128 ∣ a := by
    intro even
    rcases phase with ⟨k, hk⟩ | divisible
    · omega
    · exact Or.inr ((by decide : (128 : ℕ) ∣ 1048576).trans divisible)
  have C := makeCtx a P ha hP h3 balance shape
  have base : ∀ p ∈ ([398581, 773, 617, 103, 43, 19, 17, 13, 11, 7, 5] : List ℕ), p ∈ P := by
    intro p hp
    apply required
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have state {X Y : List ℕ} (included : ∀ p ∈ X, p ∈ P) (nd : X.Nodup)
      (excluded : ∀ p ∈ Y, p ∉ P) : St P X Y 3 := by
    refine ⟨included, nd, excluded, ?_⟩
    intro p hp small
    obtain ⟨prime, ne⟩ := hP p hp
    have := prime.two_le
    omega
  constructor
  · intro h23 h53
    have h31 : 31 ∉ P := sides.elim (fun hs => hs.2) (fun hs => (hs.2 h23).elim)
    apply cut1 C
    apply state
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h23
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h53
      exact base p hp
    · decide
    · intro p hp
      change p ∈ ([3, 31, 257] : List ℕ) at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  · intro h31
    have h23 : 23 ∉ P := sides.elim (fun hs => (hs.2 h31).elim) (fun hs => hs.2)
    by_cases h47 : 47 ∈ P
    · exact Or.inl h47
    by_cases h61 : 61 ∈ P
    · refine Or.inr ⟨h61, ?_⟩
      by_contra neither
      have h53 : 53 ∉ P := fun hp => neither (Or.inl hp)
      have h71 : 71 ∉ P := fun hp => neither (Or.inr hp)
      apply cut3 C
      apply state
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h31
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h61
        exact base p hp
      · decide
      · intro p hp
        change p ∈ ([3, 23, 47, 53, 71, 257] : List ℕ) at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exfalso
      apply cut2 C
      apply state
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h31
        exact base p hp
      · decide
      · intro p hp
        change p ∈ ([3, 23, 47, 61, 257] : List ℕ) at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
