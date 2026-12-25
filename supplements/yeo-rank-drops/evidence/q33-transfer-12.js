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
const to='REQ1=rat(Q1*6931*12,191*10000)[0],REQ2=rat(Q2*6931*12,191*10000)[0]';
let predicates=baseline.split(boundary)[0];
if (predicates.split(from).length!==2) throw Error('unique transfer targets required');
predicates=predicates.replace(from,to);
const run=`
const root=[[rat(95,100)[0],rat(107,100)[1]],
            [rat(90,100)[0],rat(104,100)[1]],
            [rat(25,1000)[0],rat(1,10)[1]],
            [rat(3,100)[0],rat(1,5)[1]]];
const r=solve(60000,{pending:[root],count:0,hist:Array(10).fill(0),steps:0});
check(r.left===0 && !r.fail && r.pending.length===0,'incomplete');
check(r.count===15159 && r.steps===7579 && 2*r.steps+1===r.count,"forest count");
check(JSON.stringify(r.hist)==="[0,1028,0,6,0,0,214,0,6332,0]","terminal histogram");
console.log(JSON.stringify({baseSHA256:"${digest}",precision:33,minimumTransferRatio:"12/191",rootCount:1,count:r.count,steps:r.steps,hist:r.hist,left:r.left}));
`;
new Function(predicates+'\n'+run)();
