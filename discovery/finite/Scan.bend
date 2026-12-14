import Base

def seen(+mask: U32, +x: U32, +m: U32) -> U32:
  (mask .|. (1 << U32.to_nat(U32.mod(x, m))) : U32)

def full(+m: U32) -> U32:
  ((1 << U32.to_nat(m)) - 1 : U32)

def missing(mask: U32, m: U32) -> U32:
  (full(m) .^. mask : U32)

def main() -> U32:
  missing(seen(0, 3, 5), 5)
