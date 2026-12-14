import Revised
def transition4 (_j y : Nat) : Nat := y + 2^(padicValNat 2 y + 4) - 1
def orbit4 : Nat → Nat := Nat.rec 3 transition4
theorem audited4 : ¬ (∃ i k : Nat, orbit4 i + 4 = 4^k) :=
  case_4 orbit4 rfl (fun _ => rfl)
#print axioms audited4

def transition9 (_j y : Nat) : Nat := y + 2^(padicValNat 2 y + 2) - 1
def orbit9 : Nat → Nat := Nat.rec 5 transition9
theorem audited9 : ¬ (∃ i k : Nat, orbit9 i + 9 = 4^k) :=
  case_9 orbit9 rfl (fun _ => rfl)
#print axioms audited9

def transition12 (_j y : Nat) : Nat := if y%6=0 then y/6+5^_j+1 else (y-4)/6+5^_j-1
def orbit12 : Nat → Nat := Nat.rec 11 transition12
theorem audited12 :  (∃ i : Nat, orbit12 i % 6 = 2) :=
  case_12 orbit12 rfl (fun _ => rfl)
#print axioms audited12

def transition13 (_j y : Nat) : Nat := if y%7=0 then y/7+5^_j+4 else (y-6)/7+5^_j-1
def orbit13 : Nat → Nat := Nat.rec 6 transition13
theorem audited13 :  (∃ i : Nat, orbit13 i % 7 = 4) :=
  case_13 orbit13 rfl (fun _ => rfl)
#print axioms audited13

def transition14 (_j y : Nat) : Nat := if y%3=0 then y/3+3^_j+3 else (y-1)/3+3^_j-1
def orbit14 : Nat → Nat := Nat.rec 8 transition14
theorem audited14 : ¬ (∃ i : Nat, orbit14 i % 3 = 0) :=
  case_14 orbit14 rfl (fun _ => rfl)
#print axioms audited14

def transition15 (_j y : Nat) : Nat := if y%3=0 then y/3+4^_j+3 else (y-2)/3+4^_j-0
def orbit15 : Nat → Nat := Nat.rec 6 transition15
theorem audited15 :  (∃ i : Nat, orbit15 i % 3 = 2) :=
  case_15 orbit15 rfl (fun _ => rfl)
#print axioms audited15

def transition16 (_j y : Nat) : Nat := if y%7=0 then y/7+5^_j+4 else (y-2)/7+5^_j-0
def orbit16 : Nat → Nat := Nat.rec 7 transition16
theorem audited16 :  (∃ i : Nat, orbit16 i % 7 = 3) :=
  case_16 orbit16 rfl (fun _ => rfl)
#print axioms audited16

def transition17 (_j y : Nat) : Nat := if y%3=0 then y/3+5^_j+2 else (y-2)/3+5^_j-1
def orbit17 : Nat → Nat := Nat.rec 5 transition17
theorem audited17 :  (∃ i : Nat, orbit17 i % 3 = 2) :=
  case_17 orbit17 rfl (fun _ => rfl)
#print axioms audited17

def transition18 (_j y : Nat) : Nat := if y%3=0 then y/3+5^_j+1 else (y-1)/3+5^_j-0
def orbit18 : Nat → Nat := Nat.rec 6 transition18
theorem audited18 :  (∃ i : Nat, orbit18 i % 3 = 1) :=
  case_18 orbit18 rfl (fun _ => rfl)
#print axioms audited18

def transition19 (_j y : Nat) : Nat := if y%4=0 then y/4+5^_j+1 else (y-1)/4+5^_j-1
def orbit19 : Nat → Nat := Nat.rec 10 transition19
theorem audited19 :  (∃ i : Nat, orbit19 i % 4 = 0) :=
  case_19 orbit19 rfl (fun _ => rfl)
#print axioms audited19

def transition20 (_j y : Nat) : Nat := if y%7=0 then y/7+3^_j+2 else (y-3)/7+3^_j-0
def orbit20 : Nat → Nat := Nat.rec 2 transition20
theorem audited20 :  (∃ i : Nat, orbit20 i % 7 = 0) :=
  case_20 orbit20 rfl (fun _ => rfl)
#print axioms audited20

def transition21 (_j y : Nat) : Nat := if y%3=0 then y/3+3^_j+1 else (y-1)/3+3^_j-0
def orbit21 : Nat → Nat := Nat.rec 3 transition21
theorem audited21 :  (∃ i : Nat, orbit21 i % 3 = 1) :=
  case_21 orbit21 rfl (fun _ => rfl)
#print axioms audited21

def transition22 (_j y : Nat) : Nat := if y%6=0 then y/6+4^_j+0 else (y-2)/6+4^_j-1
def orbit22 : Nat → Nat := Nat.rec 6 transition22
theorem audited22 :  (∃ i : Nat, orbit22 i % 6 = 4) :=
  case_22 orbit22 rfl (fun _ => rfl)
#print axioms audited22

def transition23 (_j y : Nat) : Nat := if y%4=0 then y/4+3^_j+1 else (y-3)/4+3^_j-1
def orbit23 : Nat → Nat := Nat.rec 3 transition23
theorem audited23 :  (∃ i : Nat, orbit23 i % 4 = 0) :=
  case_23 orbit23 rfl (fun _ => rfl)
#print axioms audited23

def transition24 (_j y : Nat) : Nat := 11*y*y+9*y+4
def orbit24 : Nat → Nat := Nat.rec 12 transition24
theorem audited24 :  (∃ i : Nat, orbit24 i % 19 = 1) :=
  case_24 orbit24 rfl (fun _ => rfl)
#print axioms audited24

def transition25 (_j y : Nat) : Nat := 4*y*y+12*y+0
def orbit25 : Nat → Nat := Nat.rec 18 transition25
theorem audited25 : ¬ (∃ i : Nat, orbit25 i % 17 = 5) :=
  case_25 orbit25 rfl (fun _ => rfl)
#print axioms audited25

def transition26 (_j y : Nat) : Nat := 4*y*y+0*y+1
def orbit26 : Nat → Nat := Nat.rec 4 transition26
theorem audited26 :  (∃ i : Nat, orbit26 i % 4 = 1) :=
  case_26 orbit26 rfl (fun _ => rfl)
#print axioms audited26

def transition27 (_j y : Nat) : Nat := 2*y*y+1*y+6
def orbit27 : Nat → Nat := Nat.rec 14 transition27
theorem audited27 : ¬ (∃ i : Nat, orbit27 i % 17 = 5) :=
  case_27 orbit27 rfl (fun _ => rfl)
#print axioms audited27

def transition28 (_j y : Nat) : Nat := 7*y*y+12*y+10
def orbit28 : Nat → Nat := Nat.rec 5 transition28
theorem audited28 : ¬ (∃ i : Nat, orbit28 i % 18 = 10) :=
  case_28 orbit28 rfl (fun _ => rfl)
#print axioms audited28

def transition29 (_j y : Nat) : Nat := 5*y*y+0*y+0
def orbit29 : Nat → Nat := Nat.rec 30 transition29
theorem audited29 :  (∃ i : Nat, orbit29 i % 11 = 4) :=
  case_29 orbit29 rfl (fun _ => rfl)
#print axioms audited29

def transition30 (_j y : Nat) : Nat := 9*y*y+5*y+8
def orbit30 : Nat → Nat := Nat.rec 15 transition30
theorem audited30 : ¬ (∃ i : Nat, orbit30 i % 30 = 12) :=
  case_30 orbit30 rfl (fun _ => rfl)
#print axioms audited30

def transition31 (_j y : Nat) : Nat := 6*y*y+8*y+11
def orbit31 : Nat → Nat := Nat.rec 18 transition31
theorem audited31 : ¬ (∃ i : Nat, orbit31 i % 10 = 4) :=
  case_31 orbit31 rfl (fun _ => rfl)
#print axioms audited31

def transition32 (_j y : Nat) : Nat := 9*y*y+12*y+0
def orbit32 : Nat → Nat := Nat.rec 12 transition32
theorem audited32 : ¬ (∃ i : Nat, orbit32 i % 12 = 1) :=
  case_32 orbit32 rfl (fun _ => rfl)
#print axioms audited32

def transition33 (_j y : Nat) : Nat := 9*y*y+1*y+8
def orbit33 : Nat → Nat := Nat.rec 24 transition33
theorem audited33 : ¬ (∃ i : Nat, orbit33 i % 30 = 16) :=
  case_33 orbit33 rfl (fun _ => rfl)
#print axioms audited33

def transition34 (_j y : Nat) : Nat := 11*y*y+6*y+9
def orbit34 : Nat → Nat := Nat.rec 28 transition34
theorem audited34 :  (∃ i : Nat, orbit34 i % 13 = 9) :=
  case_34 orbit34 rfl (fun _ => rfl)
#print axioms audited34

def transition35 (_j y : Nat) : Nat := 12*y*y+2*y+3
def orbit35 : Nat → Nat := Nat.rec 3 transition35
theorem audited35 : ¬ (∃ i : Nat, orbit35 i % 25 = 12) :=
  case_35 orbit35 rfl (fun _ => rfl)
#print axioms audited35

