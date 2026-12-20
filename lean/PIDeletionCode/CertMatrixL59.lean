import PIDeletionCode.CertData59

/-!
# Pure-Kernel Verification of Left Preconditioner `‖I - M J̃‖_∞ ≤ 1/8`

Each of the 56 rows is verified directly by kernel `rfl` on GMP `Nat` arithmetic
(zero `native_decide`, zero `sorry`).
-/

namespace PIDeletionCode.Cert59
set_option maxRecDepth 2000

def checkMLRow (r : Nat) : Bool :=
  Nat.ble (rowErrNormAux r 8388608 (M_rows.getD r []) 0 Jt_cols 0) 1048576

theorem checkML_0 : checkMLRow 0 = true := rfl
theorem checkML_1 : checkMLRow 1 = true := rfl
theorem checkML_2 : checkMLRow 2 = true := rfl
theorem checkML_3 : checkMLRow 3 = true := rfl
theorem checkML_4 : checkMLRow 4 = true := rfl
theorem checkML_5 : checkMLRow 5 = true := rfl
theorem checkML_6 : checkMLRow 6 = true := rfl
theorem checkML_7 : checkMLRow 7 = true := rfl
theorem checkML_8 : checkMLRow 8 = true := rfl
theorem checkML_9 : checkMLRow 9 = true := rfl
theorem checkML_10 : checkMLRow 10 = true := rfl
theorem checkML_11 : checkMLRow 11 = true := rfl
theorem checkML_12 : checkMLRow 12 = true := rfl
theorem checkML_13 : checkMLRow 13 = true := rfl
theorem checkML_14 : checkMLRow 14 = true := rfl
theorem checkML_15 : checkMLRow 15 = true := rfl
theorem checkML_16 : checkMLRow 16 = true := rfl
theorem checkML_17 : checkMLRow 17 = true := rfl
theorem checkML_18 : checkMLRow 18 = true := rfl
theorem checkML_19 : checkMLRow 19 = true := rfl
theorem checkML_20 : checkMLRow 20 = true := rfl
theorem checkML_21 : checkMLRow 21 = true := rfl
theorem checkML_22 : checkMLRow 22 = true := rfl
theorem checkML_23 : checkMLRow 23 = true := rfl
theorem checkML_24 : checkMLRow 24 = true := rfl
theorem checkML_25 : checkMLRow 25 = true := rfl
theorem checkML_26 : checkMLRow 26 = true := rfl
theorem checkML_27 : checkMLRow 27 = true := rfl
theorem checkML_28 : checkMLRow 28 = true := rfl
theorem checkML_29 : checkMLRow 29 = true := rfl
theorem checkML_30 : checkMLRow 30 = true := rfl
theorem checkML_31 : checkMLRow 31 = true := rfl
theorem checkML_32 : checkMLRow 32 = true := rfl
theorem checkML_33 : checkMLRow 33 = true := rfl
theorem checkML_34 : checkMLRow 34 = true := rfl
theorem checkML_35 : checkMLRow 35 = true := rfl
theorem checkML_36 : checkMLRow 36 = true := rfl
theorem checkML_37 : checkMLRow 37 = true := rfl
theorem checkML_38 : checkMLRow 38 = true := rfl
theorem checkML_39 : checkMLRow 39 = true := rfl
theorem checkML_40 : checkMLRow 40 = true := rfl
theorem checkML_41 : checkMLRow 41 = true := rfl
theorem checkML_42 : checkMLRow 42 = true := rfl
theorem checkML_43 : checkMLRow 43 = true := rfl
theorem checkML_44 : checkMLRow 44 = true := rfl
theorem checkML_45 : checkMLRow 45 = true := rfl
theorem checkML_46 : checkMLRow 46 = true := rfl
theorem checkML_47 : checkMLRow 47 = true := rfl
theorem checkML_48 : checkMLRow 48 = true := rfl
theorem checkML_49 : checkMLRow 49 = true := rfl
theorem checkML_50 : checkMLRow 50 = true := rfl
theorem checkML_51 : checkMLRow 51 = true := rfl
theorem checkML_52 : checkMLRow 52 = true := rfl
theorem checkML_53 : checkMLRow 53 = true := rfl
theorem checkML_54 : checkMLRow 54 = true := rfl
theorem checkML_55 : checkMLRow 55 = true := rfl

theorem checkML_all : ∀ r : Fin 56, rowErrNormAux r.val 8388608 (M_rows.getD r.val []) 0 Jt_cols 0 ≤ 1048576 := by
  intro ⟨r, hr⟩
  apply Nat.le_of_ble_eq_true
  match r, hr with
  | 0, _ => exact checkML_0
  | 1, _ => exact checkML_1
  | 2, _ => exact checkML_2
  | 3, _ => exact checkML_3
  | 4, _ => exact checkML_4
  | 5, _ => exact checkML_5
  | 6, _ => exact checkML_6
  | 7, _ => exact checkML_7
  | 8, _ => exact checkML_8
  | 9, _ => exact checkML_9
  | 10, _ => exact checkML_10
  | 11, _ => exact checkML_11
  | 12, _ => exact checkML_12
  | 13, _ => exact checkML_13
  | 14, _ => exact checkML_14
  | 15, _ => exact checkML_15
  | 16, _ => exact checkML_16
  | 17, _ => exact checkML_17
  | 18, _ => exact checkML_18
  | 19, _ => exact checkML_19
  | 20, _ => exact checkML_20
  | 21, _ => exact checkML_21
  | 22, _ => exact checkML_22
  | 23, _ => exact checkML_23
  | 24, _ => exact checkML_24
  | 25, _ => exact checkML_25
  | 26, _ => exact checkML_26
  | 27, _ => exact checkML_27
  | 28, _ => exact checkML_28
  | 29, _ => exact checkML_29
  | 30, _ => exact checkML_30
  | 31, _ => exact checkML_31
  | 32, _ => exact checkML_32
  | 33, _ => exact checkML_33
  | 34, _ => exact checkML_34
  | 35, _ => exact checkML_35
  | 36, _ => exact checkML_36
  | 37, _ => exact checkML_37
  | 38, _ => exact checkML_38
  | 39, _ => exact checkML_39
  | 40, _ => exact checkML_40
  | 41, _ => exact checkML_41
  | 42, _ => exact checkML_42
  | 43, _ => exact checkML_43
  | 44, _ => exact checkML_44
  | 45, _ => exact checkML_45
  | 46, _ => exact checkML_46
  | 47, _ => exact checkML_47
  | 48, _ => exact checkML_48
  | 49, _ => exact checkML_49
  | 50, _ => exact checkML_50
  | 51, _ => exact checkML_51
  | 52, _ => exact checkML_52
  | 53, _ => exact checkML_53
  | 54, _ => exact checkML_54
  | 55, _ => exact checkML_55
  | _ + 56, h => omega

end PIDeletionCode.Cert59
