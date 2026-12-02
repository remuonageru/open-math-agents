import Common
namespace PebbleEndpoint
def row0 (k a b c d : ℤ) : Prop := (if k + 2*b - d ≤ 0 then (if 2*b + c ≤ 1 then False else True) else (if k + b - c ≤ 1 then (if k + 2*a - c ≤ 1 then False else True) else False))
theorem endpoint0 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row0 k a b c d) : EndpointPattern k a b c (4*(k+1)+d) := by
  unfold row0 at rule
  by_cases g1 : k + 2*b - d ≤ 0
  · rw [if_pos g1] at rule
    by_cases g2 : 2*b + c ≤ 1
    · rw [if_pos g2] at rule
      contradiction
    · rw [if_neg g2] at rule
      exfalso
      omega
  · rw [if_neg g1] at rule
    by_cases g2 : k + b - c ≤ 1
    · rw [if_pos g2] at rule
      by_cases g3 : k + 2*a - c ≤ 1
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        exfalso
        omega
    · rw [if_neg g2] at rule
      contradiction
def row1 (k a b c d : ℤ) : Prop := False
theorem endpoint1 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row1 k a b c d) : EndpointPattern k a b (1*(k+1)+c) (3*(k+1)+d) := by
  unfold row1 at rule
  contradiction
def row2 (k a b c d : ℤ) : Prop := (if k - a + b - c - d ≤ -2 then (if k - a - b + c - d ≤ 0 then (if a - b + 2*c - 2*d ≤ -1 then False else True) else (if k + a + b - c - d ≤ 0 then (if a - b ≤ -1 then False else True) else True)) else (if k - a - d ≤ -1 then (if 3*a - 2*c - d ≤ -2 then False else True) else (if k + b - c - d ≤ -1 then (if k - a - 2*b - c - d ≤ -3 then False else True) else True)))
theorem endpoint2 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row2 k a b c d) : EndpointPattern k a b (2*(k+1)+c) (2*(k+1)+d) := by
  unfold row2 at rule
  by_cases g1 : k - a + b - c - d ≤ -2
  · rw [if_pos g1] at rule
    by_cases g2 : k - a - b + c - d ≤ 0
    · rw [if_pos g2] at rule
      by_cases g3 : a - b + 2*c - 2*d ≤ -1
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        have possible : (a=b ∧ (2*(k+1)+c)=(2*(k+1)+d)) := by omega
        exact Or.inl possible
    · rw [if_neg g2] at rule
      by_cases g3 : k + a + b - c - d ≤ 0
      · rw [if_pos g3] at rule
        by_cases g4 : a - b ≤ -1
        · rw [if_pos g4] at rule
          contradiction
        · rw [if_neg g4] at rule
          have possible : (a=b ∧ (2*(k+1)+c)=(2*(k+1)+d)) := by omega
          exact Or.inl possible
      · rw [if_neg g3] at rule
        have possible : (a=b ∧ (2*(k+1)+c)=(2*(k+1)+d)) ∨ (a+b=k-1 ∧ (2*(k+1)+c)=3*k+1 ∧ (2*(k+1)+d)=3*k+1) := by omega
        rcases possible with p0|p5
        · exact Or.inl p0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p5)))))
  · rw [if_neg g1] at rule
    by_cases g2 : k - a - d ≤ -1
    · rw [if_pos g2] at rule
      by_cases g3 : 3*a - 2*c - d ≤ -2
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        exfalso
        omega
    · rw [if_neg g2] at rule
      by_cases g3 : k + b - c - d ≤ -1
      · rw [if_pos g3] at rule
        by_cases g4 : k - a - 2*b - c - d ≤ -3
        · rw [if_pos g4] at rule
          contradiction
        · rw [if_neg g4] at rule
          exfalso
          omega
      · rw [if_neg g3] at rule
        have possible : (a+b=k-1 ∧ (2*(k+1)+c)=3*k+1 ∧ (2*(k+1)+d)=3*k+1) := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl possible)))))
def row3 (k a b c d : ℤ) : Prop := False
theorem endpoint3 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row3 k a b c d) : EndpointPattern k a b (1*(k+1)+d) (3*(k+1)+c) := by
  unfold row3 at rule
  contradiction
def row4 (k a b c d : ℤ) : Prop := False
theorem endpoint4 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row4 k a b c d) : EndpointPattern k a b d (4*(k+1)+c) := by
  unfold row4 at rule
  contradiction
def row5 (k a b c d : ℤ) : Prop := (if k + a + b - c ≤ 0 then True else False)
theorem endpoint5 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row5 k a b c d) : EndpointPattern k a c (1*(k+1)+b) (3*(k+1)+d) := by
  unfold row5 at rule
  by_cases g1 : k + a + b - c ≤ 0
  · rw [if_pos g1] at rule
    exfalso
    omega
  · rw [if_neg g1] at rule
    contradiction
def row6 (k a b c d : ℤ) : Prop := (if k + 2*c - d ≤ 1 then True else False)
theorem endpoint6 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row6 k a b c d) : EndpointPattern k a (1*(k+1)+b) (1*(k+1)+c) (2*(k+1)+d) := by
  unfold row6 at rule
  by_cases g1 : k + 2*c - d ≤ 1
  · rw [if_pos g1] at rule
    exfalso
    omega
  · rw [if_neg g1] at rule
    contradiction
def row7 (k a b c d : ℤ) : Prop := False
theorem endpoint7 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row7 k a b c d) : EndpointPattern k a (1*(k+1)+b) (1*(k+1)+d) (2*(k+1)+c) := by
  unfold row7 at rule
  contradiction
def row8 (k a b c d : ℤ) : Prop := False
theorem endpoint8 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row8 k a b c d) : EndpointPattern k a d (1*(k+1)+b) (3*(k+1)+c) := by
  unfold row8 at rule
  contradiction
def row9 (k a b c d : ℤ) : Prop := (if k - a + b - c - d ≤ 0 then False else (if k - a - b + c - d ≤ 4 then False else True))
theorem endpoint9 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row9 k a b c d) : EndpointPattern k a c (2*(k+1)+b) (2*(k+1)+d) := by
  unfold row9 at rule
  by_cases g1 : k - a + b - c - d ≤ 0
  · rw [if_pos g1] at rule
    contradiction
  · rw [if_neg g1] at rule
    by_cases g2 : k - a - b + c - d ≤ 4
    · rw [if_pos g2] at rule
      contradiction
    · rw [if_neg g2] at rule
      exfalso
      omega
def row10 (k a b c d : ℤ) : Prop := False
theorem endpoint10 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row10 k a b c d) : EndpointPattern k a (1*(k+1)+c) (1*(k+1)+d) (2*(k+1)+b) := by
  unfold row10 at rule
  contradiction
def row11 (k a b c d : ℤ) : Prop := (if k - a + b - c - d ≤ 0 then (if k + 2*a - b + c - d ≤ 1 then (if 3*a + b - d ≤ -3 then True else False) else (if a - b + c ≤ 1 then (if 2*k + a - c - 2*d ≤ -1 then True else False) else False)) else (if k - a - b - c + d ≤ 4 then False else True))
theorem endpoint11 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row11 k a b c d) : EndpointPattern k a d (2*(k+1)+b) (2*(k+1)+c) := by
  unfold row11 at rule
  by_cases g1 : k - a + b - c - d ≤ 0
  · rw [if_pos g1] at rule
    by_cases g2 : k + 2*a - b + c - d ≤ 1
    · rw [if_pos g2] at rule
      by_cases g3 : 3*a + b - d ≤ -3
      · rw [if_pos g3] at rule
        exfalso
        omega
      · rw [if_neg g3] at rule
        contradiction
    · rw [if_neg g2] at rule
      by_cases g3 : a - b + c ≤ 1
      · rw [if_pos g3] at rule
        by_cases g4 : 2*k + a - c - 2*d ≤ -1
        · rw [if_pos g4] at rule
          have possible : (a=1 ∧ d=k ∧ (2*(k+1)+b)=3*k ∧ (2*(k+1)+c)=3*k) := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl possible))))
        · rw [if_neg g4] at rule
          contradiction
      · rw [if_neg g3] at rule
        contradiction
  · rw [if_neg g1] at rule
    by_cases g2 : k - a - b - c + d ≤ 4
    · rw [if_pos g2] at rule
      contradiction
    · rw [if_neg g2] at rule
      exfalso
      omega
def row12 (k a b c d : ℤ) : Prop := False
theorem endpoint12 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row12 k a b c d) : EndpointPattern k a c (1*(k+1)+d) (3*(k+1)+b) := by
  unfold row12 at rule
  contradiction
def row13 (k a b c d : ℤ) : Prop := False
theorem endpoint13 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row13 k a b c d) : EndpointPattern k a d (1*(k+1)+c) (3*(k+1)+b) := by
  unfold row13 at rule
  contradiction
def row14 (k a b c d : ℤ) : Prop := False
theorem endpoint14 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row14 k a b c d) : EndpointPattern k a c d (4*(k+1)+b) := by
  unfold row14 at rule
  contradiction
def row15 (k a b c d : ℤ) : Prop := (if k - a + b - c - d ≤ 2 then (if a + 3*c ≤ 4 then True else False) else True)
theorem endpoint15 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row15 k a b c d) : EndpointPattern k b c (1*(k+1)+a) (3*(k+1)+d) := by
  unfold row15 at rule
  by_cases g1 : k - a + b - c - d ≤ 2
  · rw [if_pos g1] at rule
    by_cases g2 : a + 3*c ≤ 4
    · rw [if_pos g2] at rule
      exfalso
      omega
    · rw [if_neg g2] at rule
      contradiction
  · rw [if_neg g1] at rule
    exfalso
    omega
def row16 (k a b c d : ℤ) : Prop := False
theorem endpoint16 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row16 k a b c d) : EndpointPattern k b (1*(k+1)+a) (1*(k+1)+c) (2*(k+1)+d) := by
  unfold row16 at rule
  contradiction
def row17 (k a b c d : ℤ) : Prop := False
theorem endpoint17 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row17 k a b c d) : EndpointPattern k b (1*(k+1)+a) (1*(k+1)+d) (2*(k+1)+c) := by
  unfold row17 at rule
  contradiction
def row18 (k a b c d : ℤ) : Prop := (if k - a + b - c - d ≤ 2 then (if 2*k + b + c - 2*d ≤ 3 then True else False) else True)
theorem endpoint18 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row18 k a b c d) : EndpointPattern k b d (1*(k+1)+a) (3*(k+1)+c) := by
  unfold row18 at rule
  by_cases g1 : k - a + b - c - d ≤ 2
  · rw [if_pos g1] at rule
    by_cases g2 : 2*k + b + c - 2*d ≤ 3
    · rw [if_pos g2] at rule
      exfalso
      omega
    · rw [if_neg g2] at rule
      contradiction
  · rw [if_neg g1] at rule
    exfalso
    omega
def row19 (k a b c d : ℤ) : Prop := False
theorem endpoint19 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row19 k a b c d) : EndpointPattern k c (1*(k+1)+a) (1*(k+1)+b) (2*(k+1)+d) := by
  unfold row19 at rule
  contradiction
def row20 (k a b c d : ℤ) : Prop := (if a - b ≤ -1 then (if k + a - b - c - d ≤ 2 then False else True) else (if k - a - b + c - d ≤ 2 then (if a - b + 2*c - 2*d ≤ -2 then False else True) else True))
theorem endpoint20 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row20 k a b c d) : EndpointPattern k (1*(k+1)+a) (1*(k+1)+b) (1*(k+1)+c) (1*(k+1)+d) := by
  unfold row20 at rule
  by_cases g1 : a - b ≤ -1
  · rw [if_pos g1] at rule
    by_cases g2 : k + a - b - c - d ≤ 2
    · rw [if_pos g2] at rule
      contradiction
    · rw [if_neg g2] at rule
      exfalso
      omega
  · rw [if_neg g1] at rule
    by_cases g2 : k - a - b + c - d ≤ 2
    · rw [if_pos g2] at rule
      by_cases g3 : a - b + 2*c - 2*d ≤ -2
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        have possible : ((1*(k+1)+a)=(1*(k+1)+b) ∧ (1*(k+1)+c)=(1*(k+1)+d)) := by omega
        exact Or.inl possible
    · rw [if_neg g2] at rule
      have possible : ((1*(k+1)+a)=(1*(k+1)+b) ∧ (1*(k+1)+c)=(1*(k+1)+d)) := by omega
      exact Or.inl possible
def row21 (k a b c d : ℤ) : Prop := False
theorem endpoint21 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row21 k a b c d) : EndpointPattern k d (1*(k+1)+a) (1*(k+1)+b) (2*(k+1)+c) := by
  unfold row21 at rule
  contradiction
def row22 (k a b c d : ℤ) : Prop := False
theorem endpoint22 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row22 k a b c d) : EndpointPattern k c (1*(k+1)+a) (1*(k+1)+d) (2*(k+1)+b) := by
  unfold row22 at rule
  contradiction
def row23 (k a b c d : ℤ) : Prop := False
theorem endpoint23 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row23 k a b c d) : EndpointPattern k d (1*(k+1)+a) (1*(k+1)+c) (2*(k+1)+b) := by
  unfold row23 at rule
  contradiction
def row24 (k a b c d : ℤ) : Prop := (if k - a - b + c - d ≤ 2 then (if 2*k + 2*a - c - d ≤ 7 then (if 2*a + b - c ≤ 0 then True else False) else (if k + 2*a - d ≤ 2 then (if 2*a - c ≤ -2 then True else False) else False)) else True)
theorem endpoint24 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row24 k a b c d) : EndpointPattern k c d (1*(k+1)+a) (3*(k+1)+b) := by
  unfold row24 at rule
  by_cases g1 : k - a - b + c - d ≤ 2
  · rw [if_pos g1] at rule
    by_cases g2 : 2*k + 2*a - c - d ≤ 7
    · rw [if_pos g2] at rule
      by_cases g3 : 2*a + b - c ≤ 0
      · rw [if_pos g3] at rule
        have possible : (c=k-1 ∧ d=k ∧ k≤(1*(k+1)+a) ∧ (1*(k+1)+a)≤k+2) := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl possible))))))
      · rw [if_neg g3] at rule
        contradiction
    · rw [if_neg g2] at rule
      by_cases g3 : k + 2*a - d ≤ 2
      · rw [if_pos g3] at rule
        by_cases g4 : 2*a - c ≤ -2
        · rw [if_pos g4] at rule
          exfalso
          omega
        · rw [if_neg g4] at rule
          contradiction
      · rw [if_neg g3] at rule
        contradiction
  · rw [if_neg g1] at rule
    have possible : (c=k ∧ d=k ∧ k≤(1*(k+1)+a) ∧ 2*(1*(k+1)+a)≤3*k-1) := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (possible)))))))
def row25 (k a b c d : ℤ) : Prop := False
theorem endpoint25 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row25 k a b c d) : EndpointPattern k b c (2*(k+1)+a) (2*(k+1)+d) := by
  unfold row25 at rule
  contradiction
def row26 (k a b c d : ℤ) : Prop := False
theorem endpoint26 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row26 k a b c d) : EndpointPattern k b (1*(k+1)+c) (1*(k+1)+d) (2*(k+1)+a) := by
  unfold row26 at rule
  contradiction
def row27 (k a b c d : ℤ) : Prop := False
theorem endpoint27 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row27 k a b c d) : EndpointPattern k b d (2*(k+1)+a) (2*(k+1)+c) := by
  unfold row27 at rule
  contradiction
def row28 (k a b c d : ℤ) : Prop := False
theorem endpoint28 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row28 k a b c d) : EndpointPattern k c (1*(k+1)+b) (1*(k+1)+d) (2*(k+1)+a) := by
  unfold row28 at rule
  contradiction
def row29 (k a b c d : ℤ) : Prop := False
theorem endpoint29 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row29 k a b c d) : EndpointPattern k d (1*(k+1)+b) (1*(k+1)+c) (2*(k+1)+a) := by
  unfold row29 at rule
  contradiction
def row30 (k a b c d : ℤ) : Prop := (if a - b ≤ -1 then False else (if k - 2*b + c - d ≤ 2 then (if a - b + c - d ≤ -1 then False else True) else True))
theorem endpoint30 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a≤b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row30 k a b c d) : EndpointPattern k c d (2*(k+1)+a) (2*(k+1)+b) := by
  unfold row30 at rule
  by_cases g1 : a - b ≤ -1
  · rw [if_pos g1] at rule
    contradiction
  · rw [if_neg g1] at rule
    by_cases g2 : k - 2*b + c - d ≤ 2
    · rw [if_pos g2] at rule
      by_cases g3 : a - b + c - d ≤ -1
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        have possible : (c=d ∧ (2*(k+1)+a)=(2*(k+1)+b)) := by omega
        exact Or.inl possible
    · rw [if_neg g2] at rule
      have possible : (c=d ∧ (2*(k+1)+a)=(2*(k+1)+b)) := by omega
      exact Or.inl possible
def row31 (k a b c d : ℤ) : Prop := (if k + a - b - c - d ≤ 0 then False else (if a - b ≤ -2 then True else False))
theorem endpoint31 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row31 k a b c d) : EndpointPattern k b c (1*(k+1)+d) (3*(k+1)+a) := by
  unfold row31 at rule
  by_cases g1 : k + a - b - c - d ≤ 0
  · rw [if_pos g1] at rule
    contradiction
  · rw [if_neg g1] at rule
    by_cases g2 : a - b ≤ -2
    · rw [if_pos g2] at rule
      exfalso
      omega
    · rw [if_neg g2] at rule
      contradiction
def row32 (k a b c d : ℤ) : Prop := (if k + a - b - c - d ≤ 0 then False else (if a - b ≤ -2 then (if a + b + c - d ≤ -3 then False else True) else False))
theorem endpoint32 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c<d) (sumR : a+b+c+d=3*k-3) (rule : row32 k a b c d) : EndpointPattern k b d (1*(k+1)+c) (3*(k+1)+a) := by
  unfold row32 at rule
  by_cases g1 : k + a - b - c - d ≤ 0
  · rw [if_pos g1] at rule
    contradiction
  · rw [if_neg g1] at rule
    by_cases g2 : a - b ≤ -2
    · rw [if_pos g2] at rule
      by_cases g3 : a + b + c - d ≤ -3
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        exfalso
        omega
    · rw [if_neg g2] at rule
      contradiction
def row33 (k a b c d : ℤ) : Prop := (if k + a - b - c - d ≤ 0 then False else (if a - b ≤ -2 then (if a + b + c - d ≤ -3 then False else True) else False))
theorem endpoint33 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b<c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row33 k a b c d) : EndpointPattern k c d (1*(k+1)+b) (3*(k+1)+a) := by
  unfold row33 at rule
  by_cases g1 : k + a - b - c - d ≤ 0
  · rw [if_pos g1] at rule
    contradiction
  · rw [if_neg g1] at rule
    by_cases g2 : a - b ≤ -2
    · rw [if_pos g2] at rule
      by_cases g3 : a + b + c - d ≤ -3
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        exfalso
        omega
    · rw [if_neg g2] at rule
      contradiction
def row34 (k a b c d : ℤ) : Prop := (if k + a - b - c - d ≤ -2 then (if 2*a + c - 3*d ≤ -5 then False else True) else (if a - b ≤ -2 then (if a + b + c - d ≤ -3 then False else True) else False))
theorem endpoint34 (k a b c d : ℤ) (hk : 9≤k) (odd : k%2=1) (lo : 0≤a) (hi : d≤k) (ord0 : a<b) (ord1 : b≤c) (ord2 : c≤d) (sumR : a+b+c+d=3*k-3) (rule : row34 k a b c d) : EndpointPattern k b c d (4*(k+1)+a) := by
  unfold row34 at rule
  by_cases g1 : k + a - b - c - d ≤ -2
  · rw [if_pos g1] at rule
    by_cases g2 : 2*a + c - 3*d ≤ -5
    · rw [if_pos g2] at rule
      contradiction
    · rw [if_neg g2] at rule
      have possible : (b=c ∧ b=d ∧ (4*(k+1)+a)=b+4*k+2 ∧ b≤k) := by omega
      exact Or.inr (Or.inl possible)
  · rw [if_neg g1] at rule
    by_cases g2 : a - b ≤ -2
    · rw [if_pos g2] at rule
      by_cases g3 : a + b + c - d ≤ -3
      · rw [if_pos g3] at rule
        contradiction
      · rw [if_neg g3] at rule
        exfalso
        omega
    · rw [if_neg g2] at rule
      contradiction
end PebbleEndpoint
