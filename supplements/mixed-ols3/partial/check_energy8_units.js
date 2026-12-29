#!/usr/bin/env node
"use strict";
// Exact finite census for eight signed unit residuals, d=2 and 4|Q.
// No numerical rank, model, credential, network or external packages.
const assert=require("node:assert/strict");
const pc=new Uint8Array(512);for(let i=1;i<512;i++)pc[i]=pc[i>>1]+(i&1);const inds=x=>Array.from({length:9},(_,i)=>i).filter(i=>x>>i&1); const perm=a=>a.flatMap(v=>a.filter(w=>w!=v).map(w=>[v,w,a.find(z=>z!==v&&z!==w)]));
const cells=Array.from({length:81},(_,i)=>[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3]);const cw=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)cw.push([i,j,(i+j)%3,(2*i+j)%3]);
const cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]];const ED=cuts.map(([a,b,c,d])=>cells.map(w=>[cw.findIndex(v=>w[a]==v[a]&&w[b]==v[b]),cw.findIndex(v=>w[c]==v[c]&&w[d]==v[d])]));const ED0=cuts.map((_,v)=>Array.from({length:81},(_,k)=>ED[v].findIndex(([r,c])=>9*r+c===k)));

function symms(){const permut=a=>a.length===0?[[]]:a.flatMap(v=>permut(a.filter(x=>x!==v)).map(s=>[v,...s]));const sy=permut([0,1,2]), ax=permut([0,1,2,3]);const sols=[];const code=new Set(cw.map(v=>27*v[0]+9*v[1]+3*v[2]+v[3]));for(let A of ax)for(let a of sy)for(let b of sy)for(let c of sy)for(let d of sy){let rr=[a,b,c,d];const map=v=>27*a[v[A[0]]]+9*b[v[A[1]]]+3*c[v[A[2]]]+d[v[A[3]]];if(cw.every(v=>code.has(map(v)))) sols.push(cells.map(map));}return sols;}

function smith(A){let q=8, n=A.length,count=0;A=A.map(r=>r.map(x=>(x%8+8)%8));let k=0;while(k<n&&q>1){let m=-1,l=-1;outer:for(let i=k;i<n;i++)for(let j=k;j<n;j++)if(A[i][j]&1){m=i;l=j;break outer;}if(m<0){q>>=1;for(let i=k;i<n;i++)for(let j=k;j<n;j++)A[i][j]>>=1;continue;}[A[k],A[m]]=[A[m],A[k]];for(let i=k;i<n;i++) [A[i][k],A[i][l]]=[A[i][l],A[i][k]];const g=A[k][k]; // inverse g=g mod 8,4,2
for(let i=k+1;i<n;i++){let c=A[i][k]*g;for(let j=k+1;j<n;j++)A[i][j]=(A[i][j]-c*A[k][j])&(q-1);}k++;}return k;}
function rk2(rows){let b=[];for(let r of rows){while(r){let i=31-Math.clz32(r);if(b[i]===undefined){b[i]=r;break;}r^=b[i];}}return b.filter(x=>x!==undefined).length}
const bitc=x=>{let i=0;while(x){x&=x-1;i++}return i};

const sym=symms();const G=sym.filter(g=>{const pairs=ED[0].map((_,i)=>ED[0][g[i]]);
let row=Array(9).fill(-1),col=Array(9).fill(-1),ok=true;
for(let i=0;i<81;i++){const [a,b]=ED[0][i],[c,d]=pairs[i];if(row[a]>=0&&row[a]!==c||col[b]>=0&&col[b]!==d){ok=false;break;}row[a]=c;col[b]=d;}if(ok)return true;
row.fill(-1);col.fill(-1);for(let i=0;i<81;i++){const[a,b]=ED[0][i],[c,d]=pairs[i];if(row[a]>=0&&row[a]!==d||col[b]>=0&&col[b]!==c)return false;row[a]=d;col[b]=c;}return true;});
let used=new Set, reps=[];const pm=Array.from({length:512},(_,a)=>pc[a]===3?perm(inds(a)):null);
for(let o=1;o<512;o++){if(pc[o]!==3)continue;const O=inds(o);for(let so=1;so<512;so++){if(pc[so]!==3||o&so)continue;const tt=511^so^o;for(let S of pm[so])for(let U of pm[tt]){
let arr=O.map((p,i)=>ED0[0][9*S[i]+p]).concat(O.map((p,i)=>ED0[0][9*p+U[i]]));let key=arr.sort((a,b)=>a-b).join('.');
if(used.has(key))continue;for(let g of G)used.add(arr.map(x=>g[x]).sort((a,b)=>a-b).join('.'));reps.push(arr);
}}}
function shape8(s,c,force){let a=0,b=0;let ee=ED[c];for(let k of s){let [i,j]=ee[k];a|=1<<i;b|=1<<j;}let O=a&b,h=pc[O];if(force?h!==3:(h<3||h>5))return false;
if(h===3){if(pc[a]!==6||pc[b]!==6||(a|b)!==511)return false;for(let k of s){let[i,j]=ee[k];if((O>>i&1)&&(O>>j&1))return false;}return true;}
let rows=new Uint16Array(9);for(let k of s){let[i,j]=ee[k];if((O>>i&1)&&(O>>j&1))rows[i]|=1<<j;}return rk2(rows)<=h-3;}

function scanH3(){let gen=0,pass=[0,0,0],su=new Set,ss=[];for(let base of reps){let rr=Array.from({length:81},(_,i)=>i).filter(i=>!base.includes(i));
for(let i=0;i<rr.length;i++)for(let j=i+1;j<rr.length;j++){gen++;let s=[...base,rr[i],rr[j]];if(!shape8(s,0,true))continue;pass[0]++;if(!shape8(s,1,false))continue;pass[1]++;if(!shape8(s,2,false))continue;pass[2]++;s.sort((a,b)=>a-b);const k=s.join('.');if(su.has(k))continue;for(let g of G)su.add(s.map(i=>g[i]).sort((a,b)=>a-b).join('.'));ss.push(s);
}}return {gen,pass,ss,rs:reps.length,cg:G.length,orbs:used.size};}


function permu(a){return a.length===0?[[]]:a.flatMap(v=>permu(a.filter(x=>x!==v)).map(s=>[v,...s]));}
const part=n=>{let a=[];function f(x,m){if(x.length===n){a.push([...x]);return}for(let i=0;i<=m+1;i++){x.push(i);f(x,Math.max(i,m));x.pop()}}f([],-1);return a;};
const pcount=x=>{let n=0;while(x){x&=x-1;n++}return n;},labels=(n)=>Array.from({length:n},(_,i)=>i),bits=(m,n)=>labels(n).filter(i=>m>>i&1);
function interiorTypes(h){const gp=permu(labels(h)),mat=new Map;
function add(E){let flat=E.map(([a,b])=>h*a+b).sort((a,b)=>a-b).join('.');if(mat.has(flat))return;for(let g of gp)mat.set(E.map(([a,b])=>h*g[a]+g[b]).sort((a,b)=>a-b).join('.'),E);}
const star=[];for(let P=1;P<1<<h;P++)for(let J=1;J<1<<h;J++){
let r=pcount(P),c=pcount(J);let E=bits(P,h).flatMap(a=>bits(J,h).map(b=>[a,b]));
if(h===4&&(r-1)*(c-1)<=1)add(E);
if(h===5&&(r-1)*(c-1)===0)star.push({P,J,E});
}
if(h===5)for(let i=0;i<star.length;i++)for(let j=i+1;j<star.length;j++){
let a=star[i],b=star[j];if((a.P&b.P)||(a.J&b.J))continue;add([...a.E,...b.E]);}
return [...new Set(mat.values())];}
function graphTypes(h){let mats=interiorTypes(h),map=new Set,reps=[];let aug=0;
function put(E){
let U=new Set(E.map(e=>e[0])),V=new Set(E.map(e=>e[1])),O=[...U].filter(x=>V.has(x));if(O.length!==h)return;
let S=[...U].filter(x=>!V.has(x)).sort((a,b)=>a-b),T=[...V].filter(x=>!U.has(x)).sort((a,b)=>a-b);
if(O.some((o,i)=>!Array.from({length:h},(_,i)=>i).includes(o)))return;
O.sort((a,b)=>a-b);
let pO=permu(O),pS=permu(S),pT=permu(T);let best=null;
for(let a of pO)for(let b of pS)for(let c of pT){let d=[...a,...b,...c],iv=[];d.forEach((x,i)=>iv[x]=i);let key=E.map(([u,v])=>iv[u]*9+iv[v]).sort((x,y)=>x-y).join('.');if(best===null||key<best)best=key;}
if(map.has(best))return;map.add(best);reps.push(best.split('.').map(x=>+x).map(x=>[Math.floor(x/9),x%9]));
}
for(let E of mats){
const U=new Set(E.map(e=>e[0])),V=new Set(E.map(e=>e[1]));
const X=labels(h).filter(v=>!V.has(v)),Y=labels(h).filter(u=>!U.has(u));
for(let pi of part(X.length))for(let po of part(Y.length)){
let s=1+Math.max(-1,...pi),t=1+Math.max(-1,...po);if(h+s+t>9)continue;
let base=[...E,...X.map((x,i)=>[h+pi[i],x]),...Y.map((y,i)=>[y,h+s+po[i]])];
if(base.length===8){aug++;put(base);}else if(base.length===7){for(let a=0;a<9;a++)for(let b=0;b<9;b++){if(a<h&&b<h||base.some(([u,v])=>u===a&&v===b))continue;aug++;put([...base,[a,b]]);}}else throw Error(base.length);
}
}
return{mats:mats.length,aug,reps};
}


function smithGauge(edges){
    let pa=Array.from({length:9},(_,i)=>i);
    const root=x=>x===pa[x]?x:root(pa[x]);let free=[];
    for(let i=0;i<edges.length;i++){const[a,b]=edges[i],x=root(a),y=root(b);if(x===y)free.push(i);else pa[x]=y;}
    let pass=[];
    for(let mask=0;mask<1<<free.length;mask++){
        const g=edges.map(([a,b],i)=>[a,b,free.includes(i)&&(mask>>free.indexOf(i)&1)?-1:1]);
        const M=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>i===j?2:0));
        for(let[a,b,z]of g)M[a][b]+=z;if(smith(M)<=6)pass.push(g);
    }
    return pass;
}
const p9=permutation(Array.from({length:9},(_,i)=>i));
function* permutation(arr){if(!arr.length){yield [];return;}for(let v of arr)for(let s of permutation(arr.filter(x=>x!==v)))yield [v,...s];}
const rel=G.map(g=>{let r=Array(9).fill(-1),c=Array(9).fill(-1);for(let i=0;i<81;i++){let [a,b]=ED[0][i],[x,y]=ED[0][g[i]];if(r[a]>=0&&r[a]!==x||c[b]>=0&&c[b]!==y)return null;r[a]=x;c[b]=y;}if(!r.every((x,i)=>x===c[i]))throw Error('not common');return r;}).filter(Boolean);
let seen=new Set,repsL=[];for(let p of p9){let key=p.join('');if(seen.has(key))continue;for(let g of rel)seen.add(p.map(x=>g[x]).join(''));repsL.push(p);}
function scanLabels(graphs){let reps=new Set,out=[],stat=[];for(let {r} of graphs.flatMap(x=>x.out)){let pass=[0,0],total=0;
for(let p of repsL){let s=r.map(([a,b])=>ED0[0][9*p[a]+p[b]]).sort((x,y)=>x-y);total++;if(!shape8(s,1,false))continue;pass[0]++;if(!shape8(s,2,false))continue;pass[1]++;if(reps.has(s.join('.')))continue;for(let g of sym)reps.add(s.map(x=>g[x]).sort((a,b)=>a-b).join('.'));out.push(s);}
stat.push({r,total,pass});}return {orbits:out,stat,labels:repsL.length,cover:seen.size};}

function signedScan(ss){let hist={},v=[];for(let s of ss){let pass=0,ss2=[];for(let mask=0;mask<256;mask++){let vals=s.map((_,i)=>(mask>>i&1)?-1:1),k=0;
for(let c=0;c<3;c++){const A=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>i===j?2:0));for(let i=0;i<8;i++){const [a,b]=ED[c][s[i]];A[a][b]+=vals[i];}if(smith(A)>6)break;k++;}if(k===3){pass++;ss2.push({s,vals});}}
if(pass)v.push(...ss2);hist[pass]=(hist[pass]||0)+1;}return {n:v.length,hist,v};}


function orbitPartition(supports){
    let remaining=new Set(supports.map(s=>s.join('.'))),reps=[];
    while(remaining.size){
        const key=remaining.values().next().value,s=key.split('.').map(Number);
        const orb=new Set(sym.map(g=>s.map(x=>g[x]).sort((a,b)=>a-b).join('.')));
        for(let k of orb)remaining.delete(k);reps.push(s);
    }
    return reps;
}
assert.deepEqual(cellOfCheck(),[81,81,81]);
assert.equal(new Set(sym.map(g=>g.join("."))).size,432);
// Verify the full code automorphism action reaches each balanced cut from cut 0.
function preservesTo(g,k){for(let flip of [false,true]){let r=Array(9).fill(-1),c=Array(9).fill(-1),ok=true;for(let i=0;i<81;i++){let [a,b]=ED[0][i],[x,y]=ED[k][g[i]];if(flip)[x,y]=[y,x];if(r[a]>=0&&r[a]!==x||c[b]>=0&&c[b]!==y){ok=false;break;}r[a]=x;c[b]=y;}if(ok)return true;}return false;}
assert.deepEqual([0,1,2].map(k=>sym.filter(g=>preservesTo(g,k)).length),[144,144,144]);
function cellOfCheck(){return ED0.map(z=>new Set(z).size);}
const h3=scanH3(),s3=signedScan(h3.ss);
assert.deepEqual([h3.cg,h3.orbs,h3.rs,h3.gen,...h3.pass,h3.ss.length,s3.n],
                 [144,60480,435,1207125,91350,1956,153,54,768]);
assert.deepEqual(s3.hist,{"0":51,"256":3});
const h3Unsigned=Array.from(new Map(s3.v.map(x=>[x.s.join("."),x.s])).values());
const r3=orbitPartition(h3Unsigned);
assert.deepEqual(r3,[[7,11,21,27,34,38,40,53],[3,17,34,36,39,40,50,67]]);
console.log("h3: graph orbit reps, unsigned after shape, signed after Smith, final OA orbits:",h3.rs,h3.ss.length,s3.n,r3);
const gs=[graphTypes(4),graphTypes(5)];
const viable=gs.map(g=>({total:g.reps.length,out:g.reps.map(r=>({r,pass:smithGauge(r)})).filter(x=>x.pass.length)}));
assert.deepEqual(gs.map(x=>[x.mats,x.aug,x.reps.length]),[[15,7084,1142],[107,527,417]]);
assert.deepEqual(viable.map(v=>v.out.length),[3,3]);
const h45=scanLabels(viable),s45=signedScan(h45.orbits);
assert.deepEqual([h45.labels,h45.cover,s45.n,h45.orbits.length],[5040,362880,0,3]);
assert.deepEqual(h45.stat.map(x=>x.pass),[[109,0],[16,0],[109,0],[99,0],[201,16],[133,4]]);
console.log("h4, h5: all graph types, survivors:",viable.map(g=>[g.total,g.out.length]));
console.log("h4/h5: label orbit cover, support reps before final signed Smith, signed survivors:",h45.cover,h45.orbits,s45.n);
console.log("Only the two h3-supported representatives need the independent pencil checker.");

