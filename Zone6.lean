module
public import Tables
@[expose] public section
namespace Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def f6 (x : ℝ) : ℝ := x^3 - x^2 - x - 1
def tab6 : ℕ := 66970116876439431832156154544255909488380576340017390297370099500567623225163244437800155514915184293076010576616282298406088649042851003130678794469387361161209428239560005315925243079308309656327674194086984552761138747033088988078450923113287649867083292508995050660296148871114727469270835830929638949120

def aux6Gt : List ℕ := [key 7 8,key 14 16,key 28 32,key 56 64]
theorem aux6Gt_sound (x : ℝ) (hx : 18391 < x * 10000)
    (hp : 0 < f6 x) :
    Valid x (0 < ·) aux6Gt := by
  have ht : 0 < x * 10000 - 18391 := sub_pos.mpr hx
  refine put 7 8 ?_ ?_
  · have idn : read x 8 - read x 7 = (f6 x) * (1) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 14 16 ?_ ?_
  · have idn : read x 16 - read x 14 = (f6 x) * (x) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x : ℝ) = ((x * 10000 - 18391) + 18391) / 10000 by ring]
    positivity
  refine put 28 32 ?_ ?_
  · have idn : read x 32 - read x 28 = (f6 x) * (x^2) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^2 : ℝ) = ((x * 10000 - 18391)^2 + 36782 * (x * 10000 - 18391) + 338228881) / 100000000 by ring]
    positivity
  refine put 56 64 ?_ ?_
  · have idn : read x 64 - read x 56 = (f6 x) * (x^3) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos hp
    rw [show (x^3 : ℝ) = ((x * 10000 - 18391)^3 + 55173 * (x * 10000 - 18391)^2 + 1014686643 * (x * 10000 - 18391) + 6220367350471) / 1000000000000 by ring]
    positivity
  exact empty_valid

theorem aux6Gt_result (x : ℝ) (hx : 18391 < x * 10000) (hu : x * 10000 < 18394)
    (hp : 0 < f6 x) :
    98 ≤ count 128 x := by
  have hz := interval (a := 18391) (b := 18394) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux6Gt_sound x hx hp
  have ok : chain 18391 18394 10000 10000 aux6Gt [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,15,17,18,19,20,21,22,23,24,25,26,27,28,32,29,33,30,34,31,35,36,37,38,39,40,41,42,43,44,45,46,48,47,49,50,51,52,53,54,55,56,64,57,65,58,66,59,67,60,68,61,69,62,70,63,71,72,73,74,75,76,77,78,80,79,81,82,83,84,85,86,87,88,89,90,91,92,96,93,97,94,98] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux6Lt : List ℕ := [key 8 7,key 16 14,key 32 28,key 64 56]
theorem aux6Lt_sound (x : ℝ) (hx : 18391 < x * 10000)
    (hp : f6 x < 0) :
    Valid x (0 < ·) aux6Lt := by
  have ht : 0 < x * 10000 - 18391 := sub_pos.mpr hx
  refine put 8 7 ?_ ?_
  · have idn : read x 7 - read x 8 = (-f6 x) * (1) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (1 : ℝ) = (1) / 1 by ring]
    positivity
  refine put 16 14 ?_ ?_
  · have idn : read x 14 - read x 16 = (-f6 x) * (x) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x : ℝ) = ((x * 10000 - 18391) + 18391) / 10000 by ring]
    positivity
  refine put 32 28 ?_ ?_
  · have idn : read x 28 - read x 32 = (-f6 x) * (x^2) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^2 : ℝ) = ((x * 10000 - 18391)^2 + 36782 * (x * 10000 - 18391) + 338228881) / 100000000 by ring]
    positivity
  refine put 64 56 ?_ ?_
  · have idn : read x 56 - read x 64 = (-f6 x) * (x^3) := by
      norm_num [read, f6] <;> ring
    rw [idn]
    apply mul_pos (neg_pos.mpr hp)
    rw [show (x^3 : ℝ) = ((x * 10000 - 18391)^3 + 55173 * (x * 10000 - 18391)^2 + 1014686643 * (x * 10000 - 18391) + 6220367350471) / 1000000000000 by ring]
    positivity
  exact empty_valid

theorem aux6Lt_result (x : ℝ) (hx : 18391 < x * 10000) (hu : x * 10000 < 18394)
    (hp : f6 x < 0) :
    98 ≤ count 128 x := by
  have hz := interval (a := 18391) (b := 18394) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux6Lt_sound x hx hp
  have ok : chain 18391 18394 10000 10000 aux6Lt [0,1,2,3,4,5,6,8,7,9,10,11,12,13,16,14,17,15,18,19,20,21,22,24,23,25,26,27,32,28,33,29,34,30,35,31,36,37,38,40,39,41,42,43,44,45,48,46,49,47,50,51,52,53,54,64,56,55,65,57,66,58,67,59,68,60,69,61,70,62,72,71,63,73,74,75,76,77,80,78,81,79,82,83,84,85,86,88,87,89,90,91,96,92,97,93,98,94] = true := by decide +kernel
  exact chain_sound hz hv _ ok

def aux6Eq : List ℕ := [key 120 119,key 113 111,key 99 95,key 72 63,key 71 63]
theorem aux6Eq_sound (x : ℝ) (hx : 18391 < x * 10000)
    (hp : f6 x = 0) :
    Valid x (· = 0) aux6Eq := by
  refine put 120 119 ?_ ?_
  · have idn : read x 119 - read x 120 = (f6 x) * (- 1) := by
      norm_num [read, f6] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 113 111 ?_ ?_
  · have idn : read x 111 - read x 113 = (f6 x) * (- x) := by
      norm_num [read, f6] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 99 95 ?_ ?_
  · have idn : read x 95 - read x 99 = (f6 x) * (- x^2) := by
      norm_num [read, f6] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 72 63 ?_ ?_
  · have idn : read x 63 - read x 72 = (f6 x) * (- x^3 - 1) := by
      norm_num [read, f6] <;> ring
    rw [idn, hp]
    exact zero_mul _
  refine put 71 63 ?_ ?_
  · have idn : read x 63 - read x 71 = (f6 x) * (- x^3) := by
      norm_num [read, f6] <;> ring
    rw [idn, hp]
    exact zero_mul _
  exact empty_valid

theorem aux6Eq_result (x : ℝ) (hx : 18391 < x * 10000) (hu : x * 10000 < 18394)
    (hp : f6 x = 0) :
    96 ≤ count 128 x ∧ Profile x tab6 := by
  have hz := interval (a := 18391) (b := 18394) (x := x) (by push_cast; exact hx) (by push_cast; exact hu)
  have hv := aux6Eq_sound x hx hp
  have ok : chain 18391 18394 10000 10000 [] [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,28,29,30,31,36,37,38,39,41,42,43,44,45,46,47,50,51,52,53,54,55,57,58,59,60,61,62,63,73,74,75,76,77,78,79,82,83,84,85,86,87,89,90,91,92,93,94,95,100,101,102,103,105,106,107,108,109,110,111,114,115,116,117,118,119,121,122,123,124,125,126,127] = true := by decide +kernel
  have lower : 96 ≤ count 128 x := chain_sound hz empty_valid _ ok
  have hm : matchesReps tab6 773191017317434189163713110463981523269812316258956569903476621063244177253077864637208975941943227041491029142843251538916675355068443405685979406984025648031723233647674063636301232973759397965980886204913144257570563548206203136 96 aux6Eq = true := by decide +kernel
  exact ⟨lower,profile_sound lower hv hm⟩

end Seven
