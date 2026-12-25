'use strict';
// The independently audited q33 interval predicates are reused verbatim.
// Only the two transfer *lower targets* change, not the q33 primary model.
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const baseline = fs.readFileSync(path.join(__dirname,'q33-entropy-box-enhanced.js'),'utf8');
const digest = crypto.createHash('sha256').update(baseline).digest('hex');
if (digest !== 'f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3') throw Error('unexpected predicate source');
const boundary = '\nconst centers=';
if (baseline.split(boundary).length!==2) throw Error('diagnostic boundary');
const from='REQ1=rat(Q1*6931,16*10000)[0],REQ2=rat(Q2*6931,16*10000)[0]';
const to='REQ1=rat(Q1*6931*20,319*10000)[0],REQ2=rat(Q2*6931*20,319*10000)[0]';
let predicates=baseline.split(boundary)[0];
if (predicates.split(from).length!==2) throw Error('unique transfer targets required');
predicates=predicates.replace(from,to);
const run=`
const root=[[rat(95,100)[0],rat(107,100)[1]],
            [rat(90,100)[0],rat(104,100)[1]],
            [rat(25,1000)[0],rat(1,10)[1]],
            [rat(3,100)[0],rat(1,5)[1]]];
const queue=[root], w=[1n,1n,2n,1n], bins=Array(10).fill(0); let splits=0;
for(let i=0; i<queue.length; i++){
 if(i>100000)throw Error("cap");
 const B=queue[i];
 if(!clamp(B)){bins[0]++;continue}
 const tag=test(B); if(tag>=0){bins[tag]++;continue}
 let dim=0;for(let j=1;j<4;j++) if((B[j][1]-B[j][0])*w[j]>(B[dim][1]-B[dim][0])*w[dim])dim=j;
 let [lo,hi]=B[dim], m=(lo+hi)/2n;check(lo<m&&m<hi,"split");
 let a=B.map(x=>x.slice()),b=B.map(x=>x.slice());a[dim][1]=m;b[dim][0]=m;
 queue.push(a,b);splits++;
}
check(queue.length===1+2*splits&&bins.reduce((a,b)=>a+b,0)===1+splits,"full binary cover");
console.log(JSON.stringify({visits:queue.length,splits,bins}));
`;
new Function(predicates+'\n'+run)();
