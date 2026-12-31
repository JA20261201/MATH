#!/usr/bin/env node
"use strict";
// Enumerate all seven-contact supports with three disjoint length-two paths
// and their necessary return-corner support constraints on all three cuts.
// Certificate is finite combinatorics only; CP pencil is tested independently.
const assert=require("node:assert/strict");
const pop=new Uint8Array(512); for(let i=1;i<512;i++) pop[i]=pop[i>>1]+(i&1);
const levels=m=>Array.from({length:9},(_,i)=>i).filter(i=>(m>>i)&1);
const perms=a=>a.length===0?[[]]:a.flatMap(v=>perms(a.filter(x=>x!==v)).map(s=>[v,...s]));
const cells=Array.from({length:81},(_,i)=>[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3]);
const code=[]; for(let i=0;i<3;i++) for(let j=0;j<3;j++) code.push([i,j,(i+j)%3,(2*i+j)%3]);
const id=w=>27*w[0]+9*w[1]+3*w[2]+w[3];
const cuts=[[0,1,2,3],[0,2,1,3],[0,3,1,2]];
const endpoint=cuts.map(([a,b,c,d])=>cells.map(w=>[
    code.findIndex(v=>w[a]===v[a]&&w[b]===v[b]),
    code.findIndex(v=>w[c]===v[c]&&w[d]===v[d])]));
const cellOf=endpoint.map(E=>Array.from({length:81},(_,k)=>E.findIndex(([r,c])=>9*r+c===k)));
cellOf.forEach(v=>assert.deepEqual(v.slice().sort((a,b)=>a-b),[...Array(81).keys()]));

function shape(cut,support){
    let src=0,dst=0; for(const cell of support){
        let [i,j]=endpoint[cut][cell];src|=1<<i;dst|=1<<j;
    }
    const mid=src&dst;
    if(pop[src]!==6||pop[dst]!==6||pop[mid]!==3||(src|dst)!==511)return null;
    for(const cell of support){
        let[i,j]=endpoint[cut][cell];if((mid>>i&1)&&(mid>>j&1))return null;
    }
    return [src^mid,mid,dst^mid];
}
function inverse3(A){
    const [[a,b,c],[d,e,f],[g,h,i]]=A;
    const adj=[[e*i-f*h,c*h-b*i,b*f-c*e],[f*g-d*i,a*i-c*g,c*d-a*f],[d*h-e*g,b*g-a*h,a*e-b*d]];
    const det=a*adj[0][0]+b*adj[1][0]+c*adj[2][0];
    if(Math.abs(det)!==1)return null;
    return adj.map(row=>row.map(x=>x/det));
}
function corner(cut,support,SOT){
    const [S,O,T]=SOT.map(levels);const ids=cellOf[cut];
    const sub=(rr,cc)=>rr.map(i=>cc.map(j=>+support.includes(ids[9*i+j])));
    const P=inverse3(sub(S,O)),Q=inverse3(sub(O,T));
    if(!P||!Q)return null; // Some putative 3x3 partial incidence matrices are singular.
    const answer=[];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
        let v=0;for(let l=0;l<3;l++)v+=Q[i][l]*P[l][j];
        assert(Math.abs(v)<=1);
        answer.push([ids[9*T[i]+S[j]],v!==0]);
    }
    return answer;
}
function enumerate(n){
    let generated=0,byShape=[0,0,0],invertible=0,surv=[];
    const dedup=new Set,perm3=Array.from({length:512},(_,i)=>pop[i]===3?perms(levels(i)):[]);
    for(let o=1;o<512;o++)if(pop[o]===3){
        const O=levels(o);
        for(let so=1;so<512;so++)if(pop[so]===3&&!(o&so)){
            const tt=511^so^o;
            for(const S of perm3[so])for(const T of perm3[tt]){
                const paths=O.map((k,i)=>cellOf[0][9*S[i]+k]).concat(O.map((k,i)=>cellOf[0][9*k+T[i]]));
                for(let extra=(n===6?-1:0);extra<(n===6?0:81);extra++)if(!paths.includes(extra)){
                    generated++;const s=(n===6?[...paths]:[...paths,extra]);
                    const v0=shape(0,s);if(!v0)continue;byShape[0]++;
                    const v1=shape(1,s);if(!v1)continue;byShape[1]++;
                    const v2=shape(2,s);if(!v2)continue;byShape[2]++;
                    s.sort((x,y)=>x-y);const key=s.join(".");
                    if(dedup.has(key))continue;dedup.add(key);
                    const local=[v0,v1,v2].map((v,i)=>corner(i,s,v));
                    if(local.some(z=>!z))continue;invertible++;
                    const constraints=new Map;let ok=true;
                    for(const [c,nz] of local.flat()){
                        if(constraints.has(c)&&constraints.get(c)!==nz){ok=false;break;}
                        constraints.set(c,nz);
                    }
                    if(ok)surv.push(s);
                }
            }
        }
    }
    return {generated,byShape,dedup:dedup.size,invertible,surv};
}
function symmetries(){
    const maps=[],a3=perms([0,1,2]),a4=perms([0,1,2,3]),K=new Set(code.map(id));
    for(const A of a4)for(const a of a3)for(const b of a3)for(const c of a3)for(const d of a3){
        const f=w=>id([a[w[A[0]]],b[w[A[1]]],c[w[A[2]]],d[w[A[3]]]]);
        if(code.every(w=>K.has(f(w))))maps.push(cells.map(f));
    }
    return maps;
}
const sym=symmetries();
for(const n of [6,7]){
    const {generated,byShape,dedup,invertible,surv}=enumerate(n);
    const rep=n===6?[7,11,21,27,40,53]:[7,11,21,27,34,40,53];
    const orbit=new Set(sym.map(g=>rep.map(i=>g[i]).sort((a,b)=>a-b).join(".")));
    const real=new Set(surv.map(s=>s.join(".")));
    const observed=[generated,...byShape,dedup,invertible,surv.length,sym.length,orbit.size];
    const expected=n===6?[60480,60480,408,96,96,96,24,432,24]:
                          [4536000,1270080,8784,288,288,288,72,432,72];
    assert.deepEqual(observed,expected);assert.deepEqual(orbit,real);
    console.log({contacts:n,generated,byShape,distinctAfterThree:dedup,invertibleOnThree:invertible,
        compatible:real.size,codeAutomorphisms:sym.length,orbitSize:orbit.size,rep});
    if(process.argv.includes("--supports"))surv.forEach(s=>console.log(s.join(",")));
}

