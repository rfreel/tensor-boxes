import json
d=json.load(open('trace.json'))
for k,rows in d.items():
 for i in range(len(rows[0])):
  z=list(map(lambda r:int(r[i]),rows))
  for p in range(1,33):
   for x in range(1,9):
    for y in range(1,9):
     seq=[x*a-y*(2**n) for n,a in enumerate(z)]
     if seq[8:128]==seq[8+p:128+p] and seq[8:len(seq)-p]==seq[8+p:]:
      print(k,i,p,x,y,seq[:8+p]);break
    else:continue
    break
   else:continue
   break
