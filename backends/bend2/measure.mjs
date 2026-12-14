import b from './path.mjs';
import fs from 'node:fs';
const filters=JSON.parse(fs.readFileSync('filters.json','utf8'));
const primes=[65413,65419,65423,65437,65447,65449,65479,65497,65519,65521];
function run() {
 return primes.map(p=>{
  const [a,b1,c,d]=filters.map(m=>m.map(row=>row.map(x=>((x%p)+p)%p)));
  const out=[];
  for(const i of a)for(const j of b1)for(const k of c)for(const l of d)out.push(b.contract(p,...i,...j,...k,...l));
  return [p,out];
 });
}
let times=[], out;
for(let i=0;i<25;i++) {const t=performance.now();out=run();times.push(performance.now()-t)}
fs.writeFileSync('residues.json',JSON.stringify(out))
console.log('median_ms',times.slice(5).sort((a,b)=>a-b)[10])
