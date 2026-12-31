// SPDX-License-Identifier: LicenseRef-MITNC-1.1
// Baseline uses no closed-form group action, only two-coordinate codeword decoding.
'use strict';
const assert = require('node:assert/strict');
function assess(q,mod,lam){
function mul(x,y){let z=0;for(;y;y>>=1){if(y&1)z^=x;x<<=1;if(x&q)x^=mod;}return z;}
let cws=Array.from({length:q*q},(_,r)=>{let a=r>>Math.log2(q),b=r%q;return [a,b,a^b,a^mul(b,lam)]});
let pairs=[[0,1],[2,3],[0,2],[1,3],[0,3],[1,2]];
let codes=pairs.map(([i,j])=>{let t=[];for(let r=0;r<cws.length;r++)t[cws[r][i]*q+cws[r][j]]=r;return t});
const key=(z)=> z.join(","); 
let stats={},sample=null;
for(let u=0;u<q;u++)for(let v=0;v<q;v++)if(u||v){
let z=[0,0,u,v], queue=[z],seen=new Set([key(z)]), edges=[[],[],[]];
for(let n=0;n<queue.length;n++){z=queue[n];for(let t=0;t<3;t++){let i=pairs[2*t],j=pairs[2*t+1],l=codes[2*t][z[i[0]]*q+z[i[1]]],r=codes[2*t+1][z[j[0]]*q+z[j[1]]];edges[t].push([l,r]);let zz=z.map((a,k)=>a^cws[l][k]^cws[r][k]);if(!seen.has(key(zz))){seen.add(key(zz));queue.push(zz)}}}
let vertices=edges.map(E=>[...new Set(E.flat())].sort((a,b)=>a-b).join(','));
let valid=(vertices[0]===vertices[1]&&vertices[1]===vertices[2]&&edges.every(E=>E.length===new Set(E.map(([a,b])=>a)).size && E.every(([a,b])=>a!==b)));
assert.equal(valid,(u===0||v===0||v===u||v===mul(lam,u)),"single-orbit classification");
if(valid) assert.equal(queue.length,8);
let label=queue.length+'-'+valid;stats[label]=(stats[label]||0)+1;
if(u===0&&v===1)sample={orbit:queue.length,valid,rank:edges.map(E=>q*q-E.length/2),energy:queue.length*2};
}
return {q,lam,stats,sample};
}
for (const [q,m] of [[4,7],[8,11],[16,19],[32,37]]) {
  for(let l=2;l<(q===32?3:q);l++){
    const out=assess(q,m,l);
    assert.equal(out.stats['8-true'],4*(q-1));
    assert.deepEqual(out.sample,{orbit:8,valid:true,rank:Array(3).fill(q*q-4),energy:16});
    console.log(JSON.stringify(out));
  }
}
