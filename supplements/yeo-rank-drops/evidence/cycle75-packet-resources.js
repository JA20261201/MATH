'use strict';
// Small integer rank and multiplicity cuts, with continuous energy retained.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const dir=__dirname,src=fs.readFileSync(path.join(dir,'q33-entropy-box-enhanced.js'),'utf8');
const pinned='f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3';
if(crypto.createHash('sha256').update(src).digest('hex')!==pinned)throw Error('source');
const H=Number(process.argv[2]),D=Number(process.argv[3]||1),R=16*H-D,order=process.argv[4]||'dfs';
if(![H,D,R].every(Number.isSafeInteger)||H<1||D<1||R<1||H>5000||!['dfs','bfs'].includes(order))throw Error('arguments');
let b=src.slice(0,src.indexOf('\nconst centers='));
function replace(a,c){if(b.split(a).length!==2)throw Error('splice: '+a);b=b.replace(a,c);}
replace('REQ1=rat(Q1*6931,16*10000)[0],REQ2=rat(Q2*6931,16*10000)[0]',`REQ1=rat(Q1*6931*${H},${R}*10000)[0],REQ2=rat(Q2*6931*${H},${R}*10000)[0]`);
replace('if(feasible)return false; // interval not empty, outer box not pruned.',`
  if(feasible){
    const den=${R}n;
    // Every admissible original g is integer G/den (excess -4 multiplicity).
    // Bounds after Fourier-Motzkin are outward in physical v, not scaled integers.
    const maxG=fl(A[1]*den,16n*S);
    for(let G=0n;G<=maxG;G++){
      let nl=ln, dl=ld, nh=hn, dh=hd, ok=true;
      // At g=G/den the row a*g+b*v<=c yields b*den*v<=c*den-a*G.
      for(const [a,b,c] of L){
        const B=b*den,C=c*den-a*G;
        if(B===0n){if(C<0n){ok=false;break;}}
        else if(B>0n){if(C*dh<nh*B){nh=C;dh=B;}}
        else if((-C)*dl>nl*(-B)){nl=-C;dl=-B;}
        if(nl*dh>nh*dl){ok=false;break;}
      }
      if(!ok)continue;
      // On this enlarged segment J/R <= aa/S*v +bb/S; using its maximum is safe,
      // including negative slopes. J/R >= max(jl/S,(r1-r2)/R,0).
      const n=aa>=0n?nh:nl,d=aa>=0n?dh:dl;
      const Jhi=fl(den*(aa*n+bb*d),S*d),Jlo=ce(den*max(jl,max(0n,b1[0]-b2[1])),S);
      if(Jhi<Jlo)continue;
      // r1=J+G+m_other, r2=J2+G+m_other. Both m_other,J2 are nonnegative.
      const Jcap=min(Jhi,fl(den*b1[1],S)-G);
      if(Jlo>Jcap)continue;
      const r1lo=ce(den*b1[0],S),r2hi=fl(den*b2[1],S);
      const loss=max(0n,r1lo-r2hi),J2cap=Jcap-loss;
      const Hp=BigInt(${H})-G;if(Hp<=0n||J2cap<0n)continue;
      const D1=max(0n,33n*Hp-2n*Jcap),D2=max(0n,31n*Hp-2n*J2cap),Dbar=max(D1,D2);
      const inverse=(x,q)=>2n*(x/q)+min(2n,x%q);
      const alpha=max(inverse(D1,33n),inverse(D2,31n));
      // The greater of the two lower valuation requirements may be added to the
      // greater of the two packet charges, because both bound the same char factor.
      const xe=div(mul(LN2,add(rat(Dbar),sc(rat(alpha),138,50))),rat(1439,1000))[0];
      const degree=max(0n,r1lo-Jcap-G);
      const rankNorm=add(rat(degree),sc(LN2,2n*alpha))[0];
      const trlo=ce(den*t[0],S)+4n*G;
      const xymin=max(rankNorm,max(xe,rat(trlo)[0]+fl(xe,2n)));
      // nl/dl <= v, so an upper normalized energy A_hi cannot be exceeded.
      if((16n*G*S+xymin)*dl+den*nl*S > A[1]*den*dl){packetRejects++;continue;}
      return false;
    }
    latentRejects++;
  }
`);
const body=`
const den=${R}n;
const root=[[950000000n,1070000000n],[900000000n,1040000000n],[25000000n,100000000n],[30000000n,200000000n]],mult=[1n,1n,2n,1n];
const hist=Array(11).fill(0);let packetRejects=0,latentRejects=0, count=0,splits=0, queue=[root],start=0;
while(${order==='dfs'?'queue.length':'start<queue.length'}){
 let box=${order==='dfs'?'queue.pop()':'queue[start++]'};
 if(++count>130000)throw Error('cap');let empty=false;
 for(const i of [0,1,3]){
  const l=ce(box[i][0]*den,S),r=fl(box[i][1]*den,S);
  if(r<l){empty=true;break;}
  box[i]=[fl(l*S,den),ce(r*S,den)];
 }
 if(empty){hist[10]++;continue;}if(!clamp(box)){hist[0]++;continue;}
 const p=test(box);if(p>=0){hist[p]++;continue;}
 let i=0;for(let j=1;j<4;j++)if((box[j][1]-box[j][0])*mult[j]>(box[i][1]-box[i][0])*mult[i])i=j;
 const [a,z]=box[i],mid=fl(a+z,2n);if(mid<=a||mid>=z||z-a<500n)throw Error('unresolved box');
 for(const ab of [[a,mid],[mid,z]]){const child=box.map(x=>x.slice());child[i]=ab;queue.push(child);}splits++;
}
check(count===2*splits+1&&hist.reduce((a,b)=>a+b,0)===splits+1,'coverage');
console.log(JSON.stringify({pinned:'${pinned}',H:${H},D:${D},R:${R},order:'${order}',hist,count,splits,latentRejects,packetRejects,pending:0}));`;
new Function(b+body)();
