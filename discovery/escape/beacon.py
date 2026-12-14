from py_ecc.bls import G2Basic
from pathlib import Path
import hashlib,json
b=json.loads(Path('evidence/beacon.json').read_text())
key=bytes.fromhex(json.loads(Path('evidence/chain.json').read_text())['public_key'])
for offset in (0,1):
 msg=bytes.fromhex(b['previous_signature'])+(b['round']+offset).to_bytes(8,'big')
 ok=G2Basic.Verify(key,hashlib.sha256(msg).digest(),bytes.fromhex(b['signature']))
 print(b['round']+offset,ok)
 assert ok==(offset==0)
