// SPDX-License-Identifier: LicenseRef-MITNC-1.1
// Exact tests for the written binary tail theorem. No floating-point rank tests.
"use strict";
const assert = require("node:assert/strict");
const gcd = (a,b) => b === 0n ? a : gcd(b,a%b);
const f19 = 5n*69332245782016022615247261570208505413020193878724712262n;
const f20abs = 2n*730140480n;
assert.equal(gcd(f19,f20abs),270n);
function check(q,mod,slopes) {
  function mul(a,b) {
    let t=0;
    for (;b;b>>=1) {if (b&1) t^=a; a<<=1; if(a&q)a^=mod;}
    return t;
  }
  const inv=a=>{for(let b=1;b<q;b++)if(mul(a,b)===1)return b; throw Error("inverse");};
  const pairs=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
  const id=z=>z.reduce((a,b)=>a*q+b,0);
  let count=0, valid=0, reads=0;
  for (const l of slopes) {
    const deg=(()=>{let a=l,s=0;do{a=mul(a,a);s++}while(a!==l&&s<=20);return s;})();
    if(deg<=2)continue;
    const al=inv(1^l), S=[0,1,al,1^al];
    const words=[];
    for(let a=0;a<q;a++)for(let b=0;b<q;b++)words.push([a,b,a^b,a^mul(l,b)]);
    const dict = pairs.map(cut => cut.map(([i,j])=>{
      let d=new Map(); words.forEach((z,s)=>d.set(q*z[i]+z[j],s));
      assert.equal(d.size,q*q); return d;
    }));
    function orbit(start) {
      const queue=[start],seen=new Set([id(start)]),left=[[],[],[]];
      for(let k=0;k<queue.length;k++)for(let h=0;h<3;h++){
        const z=queue[k], [a,b]=pairs[h], [dl,dr]=dict[h];
        const L=dl.get(q*z[a[0]]+z[a[1]]),R=dr.get(q*z[b[0]]+z[b[1]]);
        assert.notEqual(L,R); left[h].push(L);
        let w=[...z];for (const i of a)w[i]=words[R][i];for (const i of b)w[i]=words[L][i];
        if(!seen.has(id(w))){seen.add(id(w));queue.push(w);}
      }
      const v=left.map(L=>[...new Set(L)].sort((a,b)=>a-b));
      return {queue,v,good:v.every(V=>V.length===queue.length&&V.toString()===v[0].toString())};
    }
    for (let u=0;u<q;u++)for(let v=0;v<q;v++)if(u||v) {
       const o=orbit([0,0,u,v]); assert.equal(o.queue.length,8);count++;
       assert.equal(o.good,!u||!v||u===v||v===mul(l,u));
       if(o.good)valid++;
    }
    // Read back signed tensor entries for normalized and translated swaps.
    for (const [x0,y0,d] of [[0,0,1],[l,1,l],[1,l,al]]) {
      const z0=x0^y0,w0=x0^mul(l,y0);
      const o=orbit([x0,y0,z0,w0^d]);
      assert.ok(o.good);
      const F=new Set(o.v[0]), off=new Set(o.queue.map(id));
      for (const sign of [-1,1]){
        // B=0 slice, every outside codeword kept; even a full deletion
        // outside F cannot change this slice (checked separately below).
        const D=new Map();const key=(i,j,k)=>16*i+4*j+k;
        for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
          const z=[x0^mul(d,S[a]),y0^mul(mul(d,inv(l)),S[b]),
                   z0^mul(mul(d,mul(1^l,inv(l))),S[c]),w0];
          const k=z[0]*q+z[1], isword=id(words[k])===id(z);
          if(isword)assert.ok(F.has(k));
          const coeff=(isword?(F.has(k)?1:2):0)+(off.has(id(z))?sign:0);
          const bits=t=>[t&1,t>>1];
          const [i,j]=bits(a),[b0,b1]=bits(b),[c0,c1]=bits(c);
          const row=2*i+j, mid=2*b1+(b0^b1),end=2*(c0^c1)+c0;
          const corrected=0+coeff*(sign**(i+b1+(c0^c1)));
          const expect=(mid>>1)===j && (end>>1)===(mid&1) && (end&1)===i ?1:0;
          assert.equal(corrected,expect);D.set(key(row,mid,end),corrected);reads++;
        }
        assert.equal([...D.values()].reduce((a,b)=>a+b,0),8);
      }
    }
  }
  return {q,syndromes:count,single_orbits:valid,checked_coefficients:reads};
}
for(const[q,mod]of [[8,11],[16,19],[32,37]]){
  // q=32 sample three slopes; q=8,16 every nonquadratic slope.
  const slopes=q===32?[2,5,11]:Array.from({length:q-2},(_,i)=>i+2);
  console.log(JSON.stringify(check(q,mod,slopes)));
}
console.log("published integer evaluations: gcd = 270");
