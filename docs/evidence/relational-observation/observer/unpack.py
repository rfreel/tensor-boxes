"""Run with Python 3 in the unpacked archive. Verifies each distinct record and reconstructs any indexed experiment."""
from pathlib import Path
import argparse,json,zlib,hashlib,collections
ROOT=Path(__file__).resolve().parent
def expand(name,block):
    x=bytearray(zlib.decompress((ROOT/'packed'/block['file']).read_bytes()))
    if name in ('world','register'):
        step={'world':512,'register':8}[name]
        try:
            import numpy as np
            a=np.frombuffer(x,dtype='uint8').reshape(-1,step)
            for j in [0,1]:np.bitwise_xor.accumulate(a[j::2],axis=0,out=a[j::2])
        except ImportError:
            for i in range(step*2,len(x)):x[i]^=x[i-step*2]
    if hashlib.sha256(x).hexdigest()+'.z'!=block['file'] or len(x)!=block['raw']:
        raise ValueError('corrupt block '+name+' '+block['file'])
    return x
def rows():
    return [json.loads(s)for s in (ROOT/'index.jsonl').read_text().splitlines()]
def verify():
    R=rows()
    seen=set();tally=collections.Counter();N=0;byte_count=0
    chain=bytes(32)
    for x in R:
        n=x['frames'];tally[x['study']]+=1;N+=n
        line=(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()
        chain=hashlib.sha256(chain+line).digest()
        if x['blocks']['world']['raw']!=n*512 or x['blocks']['register']['raw']!=n*8:raise ValueError(x)
        for name,b in x['blocks'].items():
            token=(name,b['raw'],b['file'])
            byte_count+=b['raw']
            if token not in seen:
                expand(name,b)
                seen.add(token)
    if chain.hex()!=(ROOT/'index.sha256').read_text().strip():raise ValueError('chain mismatch')
    print(len(R),N,len(seen),byte_count,tally,chain.hex(),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',type=int);a=ap.parse_args()
    if a.record is None:verify()
    else:
        x=rows()[a.record]
        dest=Path('record-%d'%a.record);dest.mkdir(exist_ok=True)
        print(x)
        for n,b in x['blocks'].items():(dest/(n+'.bin')).write_bytes(expand(n,b))
