import B from './scan.mjs';
import fs from 'node:fs';
for(const [name,rows] of Object.entries(JSON.parse(fs.readFileSync('trace.json','utf8')))){
 for(let j=0;j<rows[0].length;j++){
 const x=rows.map(r=>BigInt(r[j])), out=[];
 for(let m=2;m<=31;m++){
 const mod=BigInt(m), r=x.map(t=>Number((t%mod+mod)%mod));
 let mask=0;
 for(let k=0;k<128;k++)mask=B.seen(mask,r[k],m);
 const forbidden=B.missing(mask,m);
 if(forbidden){
 const fail=r.findIndex(t=>(forbidden>>>t)&1);
 out.push([m,forbidden,fail]);
 }
 }
 console.log(JSON.stringify([name,j,out]));
 }
}
