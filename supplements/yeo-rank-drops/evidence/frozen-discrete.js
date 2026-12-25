'use strict';
// Exact finite-residual rank/trace lattice exclusion. The only changes from
// the pinned predicates are the two transfer targets and the search cover.
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const baseline = fs.readFileSync(path.join(__dirname,'q33-entropy-box-enhanced.js'),'utf8');
const digest=crypto.createHash('sha256').update(baseline).digest('hex');
if(digest!=='f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3')throw Error('predicate hash');
const boundary='\nconst centers=';
const from='REQ1=rat(Q1*6931,16*10000)[0],REQ2=rat(Q2*6931,16*10000)[0]';
if(baseline.split(boundary).length!==2)throw Error('diagnostic boundary');
const H=Number(process.argv[2]),D=Number(process.argv[3]||1),R=16*H-D;
if(![H,D,R].every(Number.isSafeInteger)||H<1||D<1||R<1||H>5000)throw Error('invalid parameters');
const expected={13:[6401,3200,[0,527,0,5,0,0,121,0,2548,0,0]],17:[12129,6064,[0,882,0,6,0,0,163,0,5014,0,0]],18:[14107,7053,[0,1044,0,6,0,0,185,0,5819,0,0]],19:[15359,7679,[0,1020,0,9,0,0,189,0,6462,0,0]],21:[20003,10001,[0,1312,0,6,0,0,220,0,8464,0,0]]};
let base=baseline.split(boundary)[0];
if(base.split(from).length!==2)throw Error('transfer boundary');
base=base.replace(from,`REQ1=rat(Q1*6931*${H},${R}*10000)[0],REQ2=rat(Q2*6931*${H},${R}*10000)[0]`);
const run=`
const R=${R}n;
const root=[[rat(95,100)[0],rat(107,100)[1]],
 [rat(90,100)[0],rat(104,100)[1]],
 [rat(25,1000)[0],rat(1,10)[1]],
 [rat(3,100)[0],rat(1,5)[1]]];
let queue=[root],hist=Array(11).fill(0),count=0,splits=0;
while(queue.length){
 const box=queue.pop();count++;let empty=false;
 for(const j of [0,1,3]){
  const a=ce(box[j][0]*R,S),b=fl(box[j][1]*R,S);
  if(a>b){empty=true;break;}
  box[j]=[rat(a,R)[0],rat(b,R)[1]];
 }
 if(empty){hist[10]++;continue;}
 if(!clamp(box)){hist[0]++;continue;}
 const p=test(box);if(p>=0){hist[p]++;continue;}
 const widths=box.map((v,j)=>(v[1]-v[0])*(j===2?2n:1n));
 const ix=widths.indexOf(widths.reduce((a,b)=>a>b?a:b));
 if(widths[ix]<500n||count>100000)throw Error('unresolved cell');
 const m=fl(box[ix][0]+box[ix][1],2n),l=box.map(e=>[...e]),r=box.map(e=>[...e]);
 l[ix][1]=m;r[ix][0]=m;queue.push(l,r);splits++;
}
check(queue.length===0 && count===2*splits+1 && hist.reduce((a,b)=>a+b,0)===splits+1,'incomplete cover');
const expected=${JSON.stringify(D===1?expected[H]??null:null)};
if(expected)check(count===expected[0] && splits===expected[1] && JSON.stringify(hist)===JSON.stringify(expected[2]),'unexpected replay');
console.log(JSON.stringify({baseSHA256:'${digest}',precision:33,H:${H},D:${D},R:${R},hist,count,splits,pending:queue.length}));
`;
new Function(base+'\n'+run)();
