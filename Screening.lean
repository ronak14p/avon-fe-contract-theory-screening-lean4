import Agency
namespace Screen
noncomputable section
open Finset
abbrev Seq := ℕ → ℝ
variable {θ x y u W r d : Seq} {n i j : ℕ}
def Inc (n : ℕ) (x : Seq) := ∀ i j, i ≤ j → j ≤ n → x i ≤ x j
def Strict (n : ℕ) (θ : Seq) := ∀ i j, i < j → j ≤ n → θ i < θ j
def IC (n : ℕ) (θ x u : Seq) :=
  ∀ i j, i ≤ n → j ≤ n → u j + (θ i - θ j) * x j ≤ u i
def NN (n : ℕ) (x : Seq) := ∀ i, i ≤ n → 0 ≤ x i
def Down (n : ℕ) (θ x u : Seq) :=
  ∀ i, i < n → (θ (i+1) - θ i) * x i ≤ u (i+1) - u i
def rent (θ x : Seq) (i : ℕ) := ∑ k ∈ range i, (θ (k+1) - θ k) * x k

theorem sorting (s : Strict n θ) (h : IC n θ x u) : Inc n x := by
  intro i j hij hj
  rcases hij.eq_or_lt with e|l
  · exact (congrArg x e).le
  have a := h i j (hij.trans hj) hj
  have b := h j i hj (hij.trans hj)
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr (s i j l hj)) (sub_pos.mpr bad)]

theorem localBounds (s : Strict n θ) (m : Inc n x)
    (lo : Down n θ x u)
    (hi : ∀ i, i < n → u (i+1) - u i ≤ (θ (i+1) - θ i) * x (i+1))
    (ij : i ≤ j) (hj : j ≤ n) :
    (θ j - θ i) * x i ≤ u j - u i ∧ u j - u i ≤ (θ j - θ i) * x j := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have jj : j ≤ n := by omega
    obtain ⟨a,b⟩ := ih jj
    have t := (s j (j+1) (by omega) hj).le
    have v : θ i ≤ θ j := by
      rcases ij.eq_or_lt with e|l
      · rw [e]
      · exact (s i j l jj).le
    constructor
    · nlinarith [lo j hj, mul_le_mul_of_nonneg_left (m i j ij jj) (sub_nonneg.mpr t)]
    · nlinarith [hi j hj, mul_le_mul_of_nonneg_left (m j (j+1) (by omega) hj)
        (sub_nonneg.mpr v)]

theorem bindingIC (s : Strict n θ) (m : Inc n x)
    (bind : ∀ i, i < n → u (i+1) - u i = (θ (i+1) - θ i) * x i) : IC n θ x u := by
  have lo : Down n θ x u := fun i h => (bind i h).ge
  have hi : ∀ i, i < n → u (i+1) - u i ≤ (θ (i+1) - θ i) * x (i+1) := by
    intro i h
    rw [bind i h]
    exact mul_le_mul_of_nonneg_left (m i (i+1) (by omega) h)
      (sub_nonneg.mpr (s i (i+1) (by omega) h).le)
  intro i j a b
  rcases le_total i j with l|l
  · linarith [(localBounds s m lo hi l b).2]
  · linarith [(localBounds s m lo hi l a).1]

theorem rentStep (θ x : Seq) (i : ℕ) :
    rent θ x (i+1) - rent θ x i = (θ (i+1) - θ i) * x i := by
  simp [rent, sum_range_succ]

theorem rentFloor (h : Down n θ x u) (ir : 0 ≤ u 0) (hi : i ≤ n) :
    rent θ x i ≤ u i := by
  induction i with
  | zero => simpa [rent] using ir
  | succ i ih => linarith [rentStep θ x i, h i hi, ih (by omega)]

theorem extract (s : Strict n θ) (m : Inc n x) (p : NN n x) :
    IC n θ x (rent θ x) ∧ NN n (rent θ x) ∧
    ∀ v, IC n θ x v → 0 ≤ v 0 → ∀ i, i ≤ n → θ i * x i - v i ≤ θ i * x i - rent θ x i := by
  refine ⟨bindingIC s m (fun i _ => rentStep _ _ i), ?_, ?_⟩
  · intro i hi
    exact sum_nonneg fun k hk => by
      have a := mem_range.mp hk
      exact mul_nonneg (sub_nonneg.mpr (s k (k+1) (by omega) (by omega)).le) (p k (by omega))
  · intro v h ir i hi
    apply sub_le_sub_left
    apply rentFloor _ ir hi (θ := θ) (x := x)
    intro k hk
    linarith [h (k+1) k hk (by omega)]

def line (θ W : Seq) (i : ℕ) (t : ℝ) := W i * (θ i - t)
def cut (θ W : Seq) (a b : ℕ) := (W a * θ a - W b * θ b) / (W a - W b)
def Tails (n : ℕ) (W : Seq) := W (n+1) = 0 ∧ ∀ a b, a < b → b ≤ n+1 → W b < W a

theorem cutTest (θ : Seq) {a b : ℕ} (h : W b < W a) (t : ℝ) :
    (t ≤ cut θ W a b ↔ line θ W b t ≤ line θ W a t) ∧
    (t < cut θ W a b ↔ line θ W b t < line θ W a t) ∧
    (line θ W a (cut θ W a b) = line θ W b (cut θ W a b)) := by
  have pos := sub_pos.mpr h
  unfold line cut
  rw [le_div_iff₀ pos, lt_div_iff₀ pos]
  refine ⟨by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith, ?_⟩
  field_simp
  ring

structure Cert (n : ℕ) (θ W : Seq) (a : ℕ) (r d : Seq) : Prop where
  start : d a = 0
  stop : d (n+1) = 0
  dual : ∀ i, a ≤ i → i ≤ n+1 → 0 ≤ d i
  bal : ∀ i, a ≤ i → i ≤ n →
    d (i+1) - d i = line θ W i (r i) - line θ W (i+1) (r i)
  rise : ∀ i, a ≤ i → i < n → r i ≤ r (i+1)
  flat : ∀ i, a ≤ i → i < n → d (i+1) = 0 ∨ r i = r (i+1)
  first : a ≤ n → ∃ b, a < b ∧ b ≤ n+1 ∧ r a = cut θ W a b

theorem construct (θ : Seq) (w : Tails n W) (a : ℕ) (ha : a ≤ n+1) :
    ∃ r d, Cert n θ W a r d := by
  by_cases last : a = n+1
  · subst a
    exact ⟨fun _ => 0, fun _ => 0, rfl, rfl, fun _ _ _ => le_rfl, by intros; omega,
      by intros; omega, by intros; omega, by intros; omega⟩
  let S := (range (n+2)).filter (a < ·)
  have mem (b : ℕ) : b ∈ S ↔ a < b ∧ b ≤ n+1 := by
    simp only [S, mem_filter, mem_range]
    omega
  obtain ⟨b,hb,hmin⟩ := exists_min_image S (cut θ W a) ⟨n+1, (mem _).mpr (by omega)⟩
  obtain ⟨ab,bn⟩ := (mem b).mp hb
  let z := cut θ W a b
  have tie : line θ W a z = line θ W b z := (cutTest θ (w.2 a b ab bn) z).2.2
  have low (k : ℕ) (ak : a ≤ k) (kn : k ≤ n+1) : line θ W k z ≤ line θ W a z := by
    rcases ak.eq_or_lt with e|l
    · rw [e]
    exact (cutTest θ (w.2 a k l kn) z).1.mp (hmin k ((mem _).mpr ⟨l,kn⟩))
  obtain ⟨v,e,C⟩ := construct θ w b bn
  have next (h : b ≤ n) : z ≤ v b := by
    obtain ⟨k,bk,kn,eq⟩ := C.first h
    rw [eq, (cutTest θ (w.2 b k bk kn) z).1, ← tie]
    exact low k (by omega) kn
  let R := fun i => if i < b then z else v i
  let D := fun i => if i < b then line θ W a z - line θ W i z else e i
  have left (i : ℕ) (h : i ≤ b) : D i = line θ W a z - line θ W i z := by
    rcases h.eq_or_lt with eq|lt
    · subst i
      simp [D, C.start, tie]
    · simp [D, lt]
  refine ⟨R,D,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [left a ab.le, sub_self]
  · simp [D, Nat.not_lt.mpr bn, C.stop]
  · intro i ai hi
    by_cases l : i < b
    · rw [left i l.le]; exact sub_nonneg.mpr (low i ai hi)
    · simpa [D,l] using C.dual i (by omega) hi
  · intro i ai hi
    by_cases l : i < b
    · rw [left i l.le, left (i+1) l]
      simp only [R, if_pos l]
      ring
    · simpa [D,R,l,show ¬ i+1 < b by omega] using C.bal i (by omega) hi
  · intro i ai hi
    by_cases l : i < b
    · by_cases k : i+1 < b
      · simp [R,l,k]
      · have eq : i+1 = b := by omega
        simpa [R,l,k,eq] using next (by omega)
    · simpa [R,l,show ¬ i+1 < b by omega] using C.rise i (by omega) hi
  · intro i ai hi
    by_cases l : i < b
    · by_cases k : i+1 < b
      · right; simp [R,l,k]
      · left; simp [D,show i+1 = b by omega,C.start]
    · simpa [D,R,l,show ¬ i+1 < b by omega] using C.flat i (by omega) hi
  · exact fun _ => ⟨b,ab,bn,by simp [R,ab,z]⟩
termination_by n+1-a
decreasing_by omega

def alloc (r : Seq) (i : ℕ) := max 0 (r i)

theorem ordered (C : Cert n θ W 0 r d) : Inc n r ∧ Inc n (alloc r) ∧ NN n (alloc r) := by
  have m : Inc n r := by
    intro a b ab bn
    induction b, ab using Nat.le_induction with
    | base => exact le_rfl
    | succ i ai ih => exact (ih (by omega)).trans (C.rise i (by omega) bn)
  exact ⟨m, fun a b ab bn => max_le_max le_rfl (m a b ab bn), fun _ _ => le_max_left _ _⟩

theorem rightBound (w : Tails n W) (C : Cert n θ W 0 r d) (ij : i ≤ j) (jn : j ≤ n+1) :
    line θ W j (r i) + d j ≤ line θ W i (r i) + d i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    have a := C.bal j (by omega) (by omega)
    have b := mul_nonneg (sub_nonneg.mpr (w.2 j (j+1) (by omega) jn).le)
      (sub_nonneg.mpr ((ordered C).1 i j ij (by omega)))
    specialize ih (by omega)
    unfold line at *
    linarith

theorem witness (C : Cert n θ W 0 r d) (i : ℕ) (hi : i ≤ n) :
    ∃ b, i < b ∧ b ≤ n+1 ∧ line θ W b (r i) = line θ W i (r i) + d i := by
  have a := C.bal i (by omega) hi
  by_cases z : d (i+1) = 0
  · exact ⟨i+1,by omega,by omega,by linarith⟩
  have l : i < n := by
    by_contra! h
    exact z (by rw [le_antisymm hi h, C.stop])
  obtain ⟨b,hb,bn,e⟩ := witness C (i+1) l
  rw [← (C.flat i (by omega) l).resolve_left z] at e
  exact ⟨b,by omega,bn,by linarith⟩
termination_by n-i

theorem threshold (w : Tails n W) (C : Cert n θ W 0 r d) (hi : i < n) :
    alloc r i < alloc r (i+1) ↔
      ∀ b, i+1 < b → b ≤ n+1 → alloc r i < cut θ W (i+1) b := by
  constructor
  · intro sep b ib bn
    have z : d (i+1) = 0 := (C.flat i (by omega) hi).resolve_right
      (fun h => sep.ne (by simp [alloc,h]))
    have a := rightBound w C ib.le bn
    rw [z, add_zero] at a
    have l := (cutTest θ (w.2 (i+1) b ib bn) (r (i+1))).1.mpr
      ((le_add_of_nonneg_right (C.dual b (by omega) bn)).trans a)
    have z0 : 0 ≤ alloc r i := le_max_left _ _
    exact ((lt_max_iff.mp sep).resolve_left z0.not_gt).trans_le l
  · intro tests
    obtain ⟨b,ib,bn,e⟩ := witness C (i+1) hi
    have a : cut θ W (i+1) b ≤ r (i+1) := by
      rw [← not_lt, (cutTest θ (w.2 (i+1) b ib bn) (r (i+1))).2.1]
      linarith [C.dual (i+1) (by omega) (by omega)]
    exact (tests b ib bn).trans_le (a.trans (le_max_right _ _))

theorem distortion (w : Tails n W) (C : Cert n θ W 0 r d)
    (s : Strict n θ) (pos : ∀ k, k ≤ n → 0 < θ k) :
    alloc r n = θ n ∧ ∀ i, i < n → alloc r i < θ i := by
  have wp (k : ℕ) (h : k ≤ n) : 0 < W k := w.1 ▸ w.2 k (n+1) (by omega) le_rfl
  have low (i : ℕ) (hi : i < n) : r i < θ i := by
    induction i with
    | zero =>
      have a := C.bal 0 le_rfl (by omega)
      rw [C.start] at a
      have b := C.dual 1 (by omega) (by omega)
      unfold line at a
      by_contra! bad
      nlinarith [mul_pos (wp 1 hi) (sub_pos.mpr (s 0 1 (by omega) hi)),
        mul_nonneg (sub_nonneg.mpr (w.2 0 1 (by omega) (by omega)).le) (sub_nonneg.mpr bad)]
    | succ k ih =>
      rcases C.flat k (by omega) (by omega) with z|e
      · have a := C.bal (k+1) (by omega) hi.le
        rw [z] at a
        have b := C.dual (k+2) (by omega) (by omega)
        unfold line at a
        by_contra! bad
        nlinarith [mul_pos (wp (k+2) hi) (sub_pos.mpr (s (k+1) (k+2) (by omega) hi)),
          mul_nonneg (sub_nonneg.mpr (w.2 (k+1) (k+2) (by omega) (by omega)).le)
            (sub_nonneg.mpr bad)]
      · rw [← e]
        exact (ih (by omega)).trans (s k (k+1) (by omega) hi.le)
  have z : d n = 0 := by
    cases n with
    | zero => exact C.start
    | succ k =>
      rcases C.flat k (by omega) (by omega) with z|e
      · exact z
      have a := C.bal (k+1) (by omega) le_rfl
      unfold line at a
      rw [w.1, C.stop, ← e] at a
      have h := (low k (by omega)).trans (s k (k+1) (by omega) le_rfl)
      nlinarith [mul_pos (wp (k+1) le_rfl) (sub_pos.mpr h), C.dual (k+1) (by omega) (by omega)]
  have a := C.bal n (by omega) le_rfl
  unfold line at a
  rw [w.1,C.stop,z,zero_mul,sub_zero,sub_zero] at a
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left (wp n le_rfl).ne')
  exact ⟨by simp [alloc, ← eq, (pos n le_rfl).le], fun i hi =>
    max_lt (pos i hi.le) (low i hi)⟩

def mass (W : Seq) (i : ℕ) := W i - W (i+1)
def profit (n : ℕ) (θ W y u : Seq) :=
  ∑ i ∈ range (n+1), mass W i * (θ i * y i - y i ^ 2 / 2 - u i)
def virtual (n : ℕ) (θ W y : Seq) :=
  ∑ i ∈ range (n+1), (mass W i * (θ i * y i - y i ^ 2 / 2) -
    W (i+1) * (θ (i+1) - θ i) * y i)

theorem accounting (endW : W (n+1) = 0) (θ y : Seq) :
    profit n θ W y (rent θ y) = virtual n θ W y := by
  let f := fun i => W i * rent θ y i
  have z : (∑ i ∈ range (n+1), (f (i+1) - f i)) = 0 := by
    rw [sum_range_sub]
    simp [f,endW,rent]
  apply sub_eq_zero.mp
  rw [← z]
  unfold profit virtual
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold f mass
  rw [show rent θ y (i+1) = rent θ y i + (θ (i+1) - θ i) * y i by
    linarith [rentStep θ y i]]
  ring

def loss (W r d y : Seq) (i : ℕ) :=
  mass W i * (y i - alloc r i)^2 / 2 +
  mass W i * (alloc r i - r i) * y i + d (i+1) * (y (i+1) - y i)

set_option maxHeartbeats 800000 in
theorem lossIdentity (C : Cert n θ W 0 r d) (y : Seq) :
    virtual n θ W (alloc r) - virtual n θ W y = ∑ i ∈ range (n+1), loss W r d y i := by
  let f := fun i => d i * (alloc r i - y i)
  have z : (∑ i ∈ range (n+1), (f (i+1) - f i)) = 0 := by
    rw [sum_range_sub]
    simp [f, C.start, C.stop]
  rw [← add_zero (∑ i ∈ range (n+1), loss W r d y i), ← z, ← sum_add_distrib]
  unfold virtual
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have a : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := C.bal i (by omega) a
  have k : d (i+1) * (alloc r (i+1) - alloc r i) = 0 := by
    rcases a.eq_or_lt with e|l
    · simp [e,C.stop]
    rcases C.flat i (by omega) l with t|t
    · simp [t]
    · simp [alloc,t]
  have b : (alloc r i - r i) * alloc r i = 0 := by
    unfold alloc
    rcases le_total (r i) 0 with l|l
    · simp [max_eq_left l]
    · simp [max_eq_right l]
  unfold line at h
  unfold loss mass f
  have h1 := congrArg (fun z => z * (alloc r i - y i)) h
  have b1 := congrArg (fun z => (W i - W (i+1)) * z) b
  linarith only [h1,b1,k]

theorem lossPositive (w : Tails n W) (C : Cert n θ W 0 r d)
    (m : Inc n y) (p : NN n y) (hi : i ≤ n) :
    0 ≤ loss W r d y i ∧ (loss W r d y i = 0 → y i = alloc r i) := by
  have a : 0 < mass W i := sub_pos.mpr (w.2 i (i+1) (by omega) (by omega))
  have b := mul_nonneg (mul_nonneg a.le (sub_nonneg.mpr
    (show r i ≤ alloc r i from le_max_right _ _))) (p i hi)
  have c : 0 ≤ d (i+1) * (y (i+1) - y i) := by
    rcases hi.eq_or_lt with e|l
    · simp [e,C.stop]
    exact mul_nonneg (C.dual _ (by omega) (by omega)) (sub_nonneg.mpr (m _ _ (by omega) l))
  unfold loss
  constructor
  · linarith [mul_nonneg a.le (sq_nonneg (y i - alloc r i))]
  · intro e
    by_contra bad
    linarith [mul_pos a (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))]

theorem profitGap (w : Tails n W) (C : Cert n θ W 0 r d) (y u : Seq) :
    profit n θ W (alloc r) (rent θ (alloc r)) - profit n θ W y u =
    ∑ i ∈ range (n+1), (loss W r d y i + mass W i * (u i - rent θ y i)) := by
  rw [sum_add_distrib, ← lossIdentity C y, ← accounting w.1 θ y, ← accounting w.1 θ (alloc r)]
  have e : profit n θ W y (rent θ y) - profit n θ W y u =
      ∑ i ∈ range (n+1), mass W i * (u i - rent θ y i) := by
    unfold profit
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

theorem globalOptimal (s : Strict n θ) (w : Tails n W) (C : Cert n θ W 0 r d)
    (h : IC n θ y u) (p : NN n y) (ir : 0 ≤ u 0) :
    profit n θ W y u ≤ profit n θ W (alloc r) (rent θ (alloc r)) ∧
    (profit n θ W y u = profit n θ W (alloc r) (rent θ (alloc r)) →
      ∀ i, i ≤ n → y i = alloc r i ∧ u i = rent θ (alloc r) i) := by
  have m := sorting s h
  have down : Down n θ y u := by
    intro i hi
    linarith [h (i+1) i hi (by omega)]
  have gap := profitGap w C y u
  have a (i : ℕ) (hi : i ≤ n) : 0 < mass W i :=
    sub_pos.mpr (w.2 i (i+1) (by omega) (by omega))
  have b (i : ℕ) (hi : i ≤ n) := sub_nonneg.mpr (rentFloor down ir hi)
  have pos (i : ℕ) (hi : i ∈ range (n+1)) :
      0 ≤ loss W r d y i + mass W i * (u i - rent θ y i) := by
    have l := Nat.le_of_lt_succ (mem_range.mp hi)
    exact add_nonneg (lossPositive w C m p l).1 (mul_nonneg (a i l).le (b i l))
  refine ⟨sub_nonneg.mp (gap.ge.trans' (sum_nonneg pos)), ?_⟩
  intro e
  have z := (sum_eq_zero_iff_of_nonneg pos).mp (gap.symm.trans (sub_eq_zero.mpr e.symm))
  have both (i : ℕ) (hi : i ≤ n) : y i = alloc r i ∧ u i = rent θ y i := by
    have g := z i (mem_range.mpr (by omega))
    obtain ⟨l,k⟩ := lossPositive w C m p hi
    have t := mul_nonneg (a i hi).le (b i hi)
    exact ⟨k (by linarith),sub_eq_zero.mp ((mul_eq_zero.mp
      (show mass W i * (u i - rent θ y i) = 0 by linarith)).resolve_left (a i hi).ne')⟩
  intro i hi
  refine ⟨(both i hi).1, (both i hi).2.trans ?_⟩
  unfold rent
  refine sum_congr rfl fun j hj => ?_
  rw [(both j ((mem_range.mp hj).le.trans hi)).1]

theorem levelTest (w : Tails n W) (C : Cert n θ W 0 r d) (hi : i ≤ n) (t : ℝ) :
    alloc r i < t ↔ 0 < t ∧ ∀ a, a ≤ i → ∃ b, a < b ∧ b ≤ n+1 ∧ cut θ W a b < t := by
  constructor
  · intro h
    refine ⟨(ordered C).2.2 i hi |>.trans_lt h, fun a ai => ?_⟩
    obtain ⟨b,ab,bn,e⟩ := witness C a (ai.trans hi)
    have v : cut θ W a b ≤ r a := by
      rw [← not_lt,(cutTest θ (w.2 a b ab bn) (r a)).2.1]
      linarith [C.dual a (by omega) (by omega)]
    exact ⟨b,ab,bn,v.trans_lt (((ordered C).1 a i ai hi).trans_lt
      ((le_max_right _ _).trans_lt h))⟩
  · rintro ⟨p,h⟩
    apply max_lt p
    induction i with
    | zero =>
      obtain ⟨b,ab,bn,e⟩ := h 0 le_rfl
      have v := rightBound w C ab.le bn
      rw [C.start,add_zero] at v
      exact lt_of_le_of_lt ((cutTest θ (w.2 0 b ab bn) (r 0)).1.mpr
        ((le_add_of_nonneg_right (C.dual b (by omega) bn)).trans v)) e
    | succ i ih =>
      rcases C.flat i (by omega) hi with z|eq
      · obtain ⟨b,ab,bn,e⟩ := h (i+1) le_rfl
        have v := rightBound w C ab.le bn
        rw [z,add_zero] at v
        exact lt_of_le_of_lt ((cutTest θ (w.2 _ b ab bn) _).1.mpr
          ((le_add_of_nonneg_right (C.dual b (by omega) bn)).trans v)) e
      · rw [← eq]
        exact ih (by omega) (fun a ai => h a (by omega))

theorem primitiveTest (w : Tails n W) (C : Cert n θ W 0 r d) (hi : i < n) :
    alloc r i < alloc r (i+1) ↔ ∀ b, i+1 < b → b ≤ n+1 →
      0 < cut θ W (i+1) b ∧ ∀ a, a ≤ i →
        ∃ k, a < k ∧ k ≤ n+1 ∧ cut θ W a k < cut θ W (i+1) b := by
  rw [threshold w C hi]
  simp_rw [levelTest w C hi.le]

theorem optimalMenu (s : Strict n θ) (w : Tails n W) :
    ∃ r d, Cert n θ W 0 r d ∧
      let x := alloc r
      NN n x ∧ IC n θ x (rent θ x) ∧ NN n (rent θ x) ∧
      ∀ y u, IC n θ y u → NN n y → 0 ≤ u 0 →
        profit n θ W y u ≤ profit n θ W x (rent θ x) ∧
        (profit n θ W y u = profit n θ W x (rent θ x) →
          ∀ i, i ≤ n → y i = x i ∧ u i = rent θ x i) := by
  obtain ⟨r,d,C⟩ := construct θ w 0 (by omega)
  obtain ⟨_,m,p⟩ := ordered C
  obtain ⟨ic,ir,_⟩ := extract s m p
  exact ⟨r,d,C,p,ic,ir,fun _ _ => globalOptimal s w C⟩

end
end Screen
