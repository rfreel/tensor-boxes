from itertools import product
terms={0:11,15:11,3:9,12:9,5:2,10:2}
args=['p']+[f'{i}{j}' for i in 'abcd' for j in range(4)]
print('import Base\n\ndef term(+p: U32, x: U32, a: U32, b: U32, c: U32, d: U32) -> U32:')
print('  ((((((((x * a) % p) * b) % p) * c) % p) * d) % p : U32)')
print('\ndef contract('+', '.join('+'+a+': U32' for a in args)+') -> U32:')
for k,(x,y) in enumerate(product(terms,repeat=2)):
 cols=[name+str(2*((x>>i)&1)+((y>>i)&1)) for name,i in zip('abcd',range(3,-1,-1))]
 print(f'  t{k} = term(p, {terms[x]*terms[y]}, '+', '.join(cols)+')')
print('  (('+' + '.join('t'+str(i) for i in range(36))+') % p : U32)')
print('\ndef main() -> U32:\n  contract(65521, '+', '.join(['1','0','0','0']*4)+')')
