module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f7 (x : ℝ) : ℝ := x^5 - x - 1
def tab7 : ℕ := 66970116165054800125104249267880347421336686533855960680621622203314449647630834675659129050106193268920717002959077696208179650103343788827838150067168927673339688713044171003245383591829283341846385566757661501112015969212913633668946827041025478116867523386740879853254614748528273079143550396569820987648

def aux7Gt : List ℕ := [key 3 32,key 6 64,key 36 65]
theorem aux7Gt_sound (x : ℝ) (hx : 11672 < x * 10000)
    (hp : 0 < f7 x) :
    Valid x (0 < ·) aux7Gt := by
  have ht : 0 < x * 10000 - 11672 := sub_pos.mpr hx
  refine put 3 32 ?_ ?_
  · have idn : read x 32 - read x 3 = (f7 x) * (1) := by
      norm_num [read, f7] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 6 64 ?_ ?_
  · have idn : read x 64 - read x 6 = (f7 x) * (x) := by
      norm_num [read, f7] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 11672) + 11672) / 10000 by ring]
    positivity
  refine put 36 65 ?_ ?_
  · have idn : read x 65 - read x 36 = (f7 x) * (x - 1) := by
      norm_num [read, f7] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x - 1 : ℝ) = ((x * 10000 - 11672) + 1672) / 10000 by ring]
    positivity
  exact empty_valid

theorem aux7Gt_result (x : ℝ) (hx : 11672 < x * 10000) (hu : x * 10000 < 11675)
    (hp : 0 < f7 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 11672) (b := 11675) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux7Gt_sound x hx hp
  have ok : chain 11672 11675 10000 10000 aux7Gt [0,1,2,4,8,16,3,32,5,6,64,9,10,17,12,18,33,20,34,24,7,36,65,66,11,40,68,13,19,48,14,72,21,35,22,80,25,37,26,38,67,96,41,28,69,42,49,70,15,44,73,50,74,23,52,81,76,82,27,56,39,97,84,29,98,43,30,88,71,100,45,51,46,75,104,53,77,54,83,112,57,78,85,58,99,86,31,60,89,101,90,102,47,105,92,106,55,113] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux7Lt : List ℕ := [key 32 3,key 64 6,key 65 36]
theorem aux7Lt_sound (x : ℝ) (hx : 11672 < x * 10000)
    (hp : f7 x < 0) :
    Valid x (0 < ·) aux7Lt := by
  have ht : 0 < x * 10000 - 11672 := sub_pos.mpr hx
  refine put 32 3 ?_ ?_
  · have idn : read x 3 - read x 32 = (-f7 x) * (1) := by
      norm_num [read, f7] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 64 6 ?_ ?_
  · have idn : read x 6 - read x 64 = (-f7 x) * (x) := by
      norm_num [read, f7] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 11672) + 11672) / 10000 by ring]
    positivity
  refine put 65 36 ?_ ?_
  · have idn : read x 36 - read x 65 = (-f7 x) * (x - 1) := by
      norm_num [read, f7] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x - 1 : ℝ) = ((x * 10000 - 11672) + 1672) / 10000 by ring]
    positivity
  exact empty_valid

theorem aux7Lt_result (x : ℝ) (hx : 11672 < x * 10000) (hu : x * 10000 < 11675)
    (hp : f7 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 11672) (b := 11675) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux7Lt_sound x hx hp
  have ok : chain 11672 11675 10000 10000 aux7Lt [0,1,2,4,8,16,32,3,5,64,6,9,10,17,12,18,33,20,34,24,65,36,7,66,40,11,68,13,48,19,72,14,21,35,80,22,25,37,26,96,67,38,41,28,69,42,49,70,73,44,15,50,74,81,52,23,76,82,56,27,97,39,84,29,98,43,88,30,100,71,45,51,104,75,46,53,77,112,83,54,57,78,85,58,99,86,89,60,31,101,90,102,105,47,92,106,113,55] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux7Eq : List ℕ := [key 124 95,key 121 63,key 91 62]
theorem aux7Eq_sound (x : ℝ) (hx : 11672 < x * 10000)
    (hp : f7 x = 0) :
    Valid x (· = 0) aux7Eq := by
  refine put 124 95 ?_ ?_
  · have idn : read x 95 - read x 124 = (f7 x) * (- 1) := by
      norm_num [read, f7] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 121 63 ?_ ?_
  · have idn : read x 63 - read x 121 = (f7 x) * (- x) := by
      norm_num [read, f7] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 91 62 ?_ ?_
  · have idn : read x 62 - read x 91 = (f7 x) * (- x + 1) := by
      norm_num [read, f7] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux7Eq_result (x : ℝ) (hx : 11672 < x * 10000) (hu : x * 10000 < 11675)
    (hp : f7 x = 0) :
    96 ≤ count 128 x ∧ Profile x tab7 := by
  have hz := interval (a := 11672) (b := 11675) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux7Eq_sound x hx hp
  have ok : chain 11672 11675 10000 10000 [] [0,1,2,4,8,16,32,5,64,9,10,17,12,18,33,20,34,24,65,66,40,68,13,48,72,21,35,80,25,37,26,96,41,28,69,42,49,70,73,50,74,81,76,82,56,97,84,29,98,43,88,100,45,51,104,53,77,112,57,78,85,58,99,86,89,101,90,102,105,92,106,113,108,114,59,116,61,120,103,93,107,94,109,115,110,117,118,121,122,124,111,119,123,125,126,127] = true := by decide +kernel
  have lower : 96 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab7 773191016954531783707053395767379011991925241908409312866897283483687860081320500390041811033333105893768141863472867315721056283280090090934687997316750991478286153382216649648149898631577746749337484223215761938877875452209398016 96 aux7Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
