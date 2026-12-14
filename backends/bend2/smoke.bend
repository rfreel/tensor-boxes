import Base

def sq(+x: U32) -> U32:
  (x * x : U32)

def square_ok() -> {sq(9) == 81 : U32}:
  {==}

def main() -> U32:
  sq(9)
