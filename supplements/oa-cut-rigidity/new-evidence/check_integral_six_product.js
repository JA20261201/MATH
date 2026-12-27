
// Integral six-product exclusion over Z/4 on the six remaining support orbits.
// Node >=18, no packages. Cells 27a+9b+3c+e; a product direction is 4 masks (1..7).
"use strict";
const rg=n=>Array.from({length:n},(_,i)=>i), bit=i=>1n<<BigInt(i);
const xyz=rg(81).map(i=>[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3]);
const code=xyz.map(([a,b,c,e])=>+((a+b)%3===c&&(2*a+b)%3===e));
const prod = [];
function rect(c){let z=0n;for(let i=0;i<81;i++)if(xyz[i].every((v,j)=> c[j]&(1<<v)))z|=bit(i);return z}
for(let a=1;a<8;a++)for(let b=1;b<8;b++)for(let c=1;c<8;c++)for(let d=1;d<8;d++){let u=[a,b,c,d];prod.push({u,m:rect(u),t:u.flatMap((x,i)=>[1,2,4].map(y=>rect(u.map((v,j)=>j===i?y:v))))})}
function rowbasis(rows){let E=[];for(let x of rows){for(let [k,v] of E)if(x&k)x^=v;if(x){let k=1n<<BigInt(x.toString(2).length-1);let i=E.findIndex(r=>r[0]<k);if(i<0)i=E.length;E.splice(i,0,[k,x])}}return E}
function proj(E,x){for(let [k,v] of E)if(x&k)x^=v;return x}
function flatten(X,l){let other=[1,2,3].filter(i=>i!==l);let A=rg(9).map(()=>Array(9).fill(0));xyz.forEach((v,i)=>A[3*v[0]+v[l]][3*v[other[0]]+v[other[1]]]=X[i]);return A}
function kern(A){let rows=A.map(r=>r.slice()),pack=v=>v.reduce((s,x,i)=>s|((x&1)<<i),0),M=rg(512).map(k=>rows.map(row=>row.reduce((s,v,i)=>s+v*((k>>i)&1),0)));let image=new Set(M.map(pack));return rg(512).filter(k=>!(pack(M[k]))&&image.has(pack(M[k].map(v=>v/2))))}
function points(X){let P=prod;const dims=[];for(let l of [1,2,3]){let cd=[1,2,3].filter(i=>i!==l),ab=[0,l],A=flatten(X,l);for(let [B,axes] of [[A,cd],[A[0].map((_,i)=>A.map(r=>r[i])),ab]]){let K=kern(B);dims.push(Math.log2(K.length));if(K.length<8)throw Error("already rank > 6");if(K.length!==8)continue;
 P=P.filter(({u})=>!K.some(k=>{let p=0;for(let i=0;i<9;i++)p^=(k>>i)&(u[axes[0]]>>Math.floor(i/3))&(u[axes[1]]>>(i%3))&1;return p}));}}
return {P,dims}}
function* choose(n,k,a=0){if(k===0){yield [];return}for(let j=a;j<=n-k;j++)for(let v of choose(n,k-1,j+1))yield [j,...v]}
function oddsets(P,w,k){let a=Math.floor(k/2),b=k-a,dict=new Map,ret=[];for(let L of choose(P.length,a)){let x=L.reduce((v,i)=>v^P[i].m,0n);if(!dict.has(x))dict.set(x,[]);dict.get(x).push(L)}
for(let R of choose(P.length,b)){let x=R.reduce((v,i)=>v^P[i].m,w);for(let L of dict.get(x)||[])if(!L.length||!R.length||L[L.length-1]<R[0])ret.push([...L,...R])}return ret}
function check(X){const {P,dims}=points(X);let lo=0n,hi=0n;X.forEach((x,i)=>{if(x&1)lo|=bit(i);if(x&2)hi|=bit(i)});let ns=[],stats=[];for(let k=0;k<=6;k++){const seeds=oddsets(P,lo,k);ns.push(seeds.length);let cnt=0;
 for(let L of seeds){if(k<3)throw Error("This verifier supports at most one duplicate pair; low parity case needs separate handling.");let v=hi,t=0n;for(let i of L){v^=t&P[i].m;t^=P[i].m}
 for(let d=-1;d<(k<=4?P.length:0);d++){const E=rowbasis([...L,...(d<0?[]:[d])].flatMap(i=>P[i].t)),w=proj(E,v),e=6-k-2*Number(d>=0);cnt++;if(!w)return {exists:true,k,L,d};
 if(!e)continue;let Q=new Set(P.map(c=>proj(E,c.m)));if(Q.has(w))return {exists:true,k,L,d};
 if(e>=2){for(let x of Q)if(Q.has(w^x))return {exists:true,k,L,d}}
 if(e>=3){for(let x of Q)for(let y of Q)if(Q.has(w^x^y))return {exists:true,k,L,d}}
 }}
 stats.push(cnt)}return {exists:false,points:P.length,dims,odd:ns,tests:stats}}
const supports=[[1,5,38,76],[1,5,69,76],[1,4,59,73],[1,5,20,76],[1,5,43,76],[1,5,71,76]];
for(let s of supports){let signs=new Set;for(let a=0;a<4096;a++)signs.add(s.reduce((m,z,k)=>m|(xyz[z].reduce((q,x,j)=>q^((a>>(3*j+x))&1),0)<<k),0));if(signs.size!==16)throw Error("sign orbit");const r=check(code.map((x,i)=>2*x+Number(s.includes(i))));if(r.exists)throw Error("candidate");console.log({s,...r})}

const Z=Array(81).fill(0), cs=xyz.filter((_,i)=>code[i]).slice(0,6);cs.forEach((co,j)=>xyz.forEach((v,i)=>{let n=j<4?1:2;for(let k=0;k<4;k++)n*=Number(v[k]===co[k])+2*Number(j<4 && k===j && v[k]===(co[k]+1)%3);Z[i]+=n}));const pos=check(Z);if(!pos.exists)throw Error("positive control failed");console.log({positive_control:pos});


// Integer seven-product explicit upper witness. Check every congruence, not just cuts.
const witness=['322/122/112/210','320/102/012/211','232/212/201/210','201/201/212/210','200/101/011/011','002/010/100/011','222/111/101/010'].map(w=>w.split('/').map(v=>[...v].map(Number)));
const support=[1,5,43,76], correction=xyz.map((v,i)=>{const n=witness.reduce((s,w)=>s+w.reduce((p,a,k)=>p*a[v[k]],1),0);return (n-2*code[i]-Number(support.includes(i)))/4});if(!correction.every(Number.isInteger))throw Error('seven-product construction');console.log({sevenProductWitness:true,energy:4,nonzeroCorrection:correction.filter(Boolean).length});
const extra=[[0,2,1,1],[1,2,2,2],[2,0,1,2],[2,1,2,0]];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const p=new Set(extra.map(v=>3*v[i]+v[j]));if(p.size!==4||p.has(0)||p.has(1)&&p.has(3))throw Error('pair projection');}console.log({saturatedCounterexamplePairProjections:true});
