import LeafGeometry
import UpperEndpoint
namespace PebbleEndpoint
open OMA.S_oeis_a347637 PebbleQuotient PebbleH4

def capAtom (k : ℤ) (q : Position) (r : V → ℤ) (i j u v : V) : Prop :=
  r u=k ∧ r v=k ∧ (
    (q i=0 ∧ q j=0 ∧ q u=0 ∧ q v=4 ∧ r i=r j ∧ (r i=0 ∨ r i=1)) ∨
    (q i=0 ∧ q j=1 ∧ q u=0 ∧ q v=3 ∧ r i=0 ∧ r j=0) ∨
    (q i=1 ∧ q j=3 ∧ q u=0 ∧ q v=0 ∧ r i≤r j))
def capRaw (k : ℤ) (q : Position) (r : V → ℤ) := pairedRaw q r ∨ anyRoute (capAtom k q r)
def terminal (k : ℤ) (n : ℕ) (q : Position) (r : V → ℤ) : Prop :=
  match n with
  | 4 => capRaw k q r
  | 5 => fiveRaw k q r
  | 6 => sixRaw q r
  | _ => False

def moves : List (V × V) := [(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2)]
def legalMoves (q : Position) := moves.filter (fun m => decide (0<q m.1))

theorem legalMoves_iff (s : State) {i j : V} : (i,j) ∈ legalMoves s.q ↔ s.legal i j := by
  have h : ∀ i j : V, (i,j) ∈ moves ↔ i≠j := by decide
  simp [legalMoves,h,State.legal]

def allList {α} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ allList p xs

def someList {α} (p : α → Prop) : List α → Prop
  | [] => False
  | x :: xs => p x ∨ someList p xs

theorem allList_iff {α} (p : α → Prop) (xs : List α) : allList p xs ↔ ∀ x∈xs,p x := by
  induction xs with | nil => simp [allList] | cons x xs h => simp [allList,h]

theorem someList_iff {α} (p : α → Prop) (xs : List α) : someList p xs ↔ ∃ x∈xs,p x := by
  induction xs with | nil => simp [someList] | cons x xs h => simp [someList,h]

def vec {α} (f : V → α) : V → α := ![f 0,f 1,f 2,f 3]
@[simp] theorem vec_at {α} (f : V → α) (i : V) : vec f i = f i := by fin_cases i <;> rfl

def nextQ (q : Position) (pos : Bool) (i j : V) := vec (fun a =>
  if a=i then q a-1 else if a=j ∧ pos=true then q a+1 else q a)
def nextR (k : ℤ) (r : V → ℤ) (pos : Bool) (j : V) := vec (fun a =>
  if a=j then (if pos then r a-1 else k) else r a)

/-- One move of the normalized integer program. The continuation receives its rank, quotients and remainders. -/
def transfer (k : ℤ) (n : ℕ) (q : Position) (r : V → ℤ) (i j : V)
    (P : ℕ → Position → (V → ℤ) → Prop) : Prop :=
  if 0<r j then P n (nextQ q true i j) (nextR k r true j)
  else P (n-1) (nextQ q false i j) (nextR k r false j)

theorem transfer_iff (k : ℕ) (s : State) (i j : V) (L : s.legal i j)
    (P : ℕ → Position → (V → ℤ) → Prop) :
    transfer k s.rank s.q (inZ s) i j P ↔
    P (s.step k i j).rank (s.step k i j).q (inZ (s.step k i j)) := by
  have rank := rank_step (k:=k) L
  by_cases zero : s.r j=0
  · have guard : ¬ 0 < inZ s j := by simp [inZ,zero]
    rw [transfer,if_neg guard]
    have R : s.rank-1=(s.step k i j).rank := by simp [zero] at rank;omega
    rw [R]
    suffices h : nextQ s.q false i j=(s.step k i j).q ∧ nextR k (inZ s) false j=inZ (s.step k i j) by rw [h.1,h.2]
    constructor <;> funext a
    · simp [nextQ,State.step,zero]
    · by_cases h : a=j <;> simp [nextR,inZ,State.step,zero,h]
  · have guard : 0 < inZ s j := by dsimp [inZ];omega
    rw [transfer,if_pos guard]
    have R : s.rank=(s.step k i j).rank := by simp [zero] at rank;omega
    rw [R]
    suffices h : nextQ s.q true i j=(s.step k i j).q ∧ nextR k (inZ s) true j=inZ (s.step k i j) by rw [h.1,h.2]
    constructor <;> funext a
    · simp [nextQ,State.step,zero]
    · by_cases h : a=j
      · subst a;simp [nextR,inZ,State.step,zero,Nat.cast_sub (show 1≤s.r j by omega)] <;> omega
      · simp [nextR,inZ,State.step,zero,h]

def hasReply (k : ℤ) (n : ℕ) (q : Position) (r : V → ℤ) : Prop :=
  someList (fun u : V × V => transfer k n q r u.1 u.2 (terminal k)) (legalMoves q)
def rawReplies (k : ℤ) (n : ℕ) (q : Position) (r : V → ℤ) : Prop :=
  allList (fun m : V × V => transfer k n q r m.1 m.2 (hasReply k)) (legalMoves q)

theorem rawReplies_iff (k : ℕ) (s : State) :
    rawReplies k s.rank s.q (inZ s) ↔ ∀ i j, s.legal i j → let t:=s.step k i j
      ∃ a b, t.legal a b ∧ let w := t.step k a b; terminal k w.rank w.q (inZ w) := by
  simp only [rawReplies,allList_iff,Prod.forall,legalMoves_iff]
  apply forall_congr';intro i;apply forall_congr';intro j
  apply forall_congr';intro legal
  rw [transfer_iff k s i j legal,hasReply,someList_iff]
  simp only [Prod.exists,legalMoves_iff]
  apply exists_congr;intro a;apply exists_congr;intro b
  exact and_congr_right (fun E => transfer_iff k _ a b E _)

def rawSixClosed (k : ℕ) := ∀ s : State, s.bounded k → s.rank=6 → Even (s.total k) →
  s.total k≤7*k+1 → (sixRaw s.q (inZ s) ↔ rawReplies k 6 s.q (inZ s))

end PebbleEndpoint
#print axioms PebbleEndpoint.rawReplies_iff
