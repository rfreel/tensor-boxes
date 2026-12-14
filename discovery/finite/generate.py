import json
def trace(z,f,p):
 out=[]
 for i in range(2049):
  assert p(*z),(i,z)
  out.append(list(map(str,z)))
  z=f(*z)
 return out
x={'3':trace((2,),lambda a:(a+4*(a&-a)-1,),lambda a:bool(a&(a-1)) or a%3!=1),
'4':trace((2,1),lambda a,b:(a//3+b+1 if a%3==0 else (a-2)//3+b-1,2*b),lambda a,b:a%3!=1),
'anti':trace((8,0),lambda a,b:(3*a//2,b+(2 if a%2==0 else -1)),lambda a,b:b>=0)}
json.dump(x,open('trace.json','w'))
a,b=8,0
for i in range(1,100001):
 b+=2 if a%2==0 else -1
 a+=a>>1
 assert b>=0
print('antihydra prefix',i,a.bit_length(),b)
def collatz(n):
 it=0
 while n!=1 and it<4096:
  n=3*n+1 if n&1 else n//2
  it+=1
 assert n==1
 return it
print('collatz 1..100000 max steps and start',max((collatz(n),n) for n in range(1,100001)))
