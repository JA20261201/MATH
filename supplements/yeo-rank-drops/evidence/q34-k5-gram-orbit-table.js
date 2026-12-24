// Exact upper product bounds for the q34 fifth-drop W=28 branch.
const S=1000000n, r=49;
let checked=0, impossible=0;
for(let m=1;m<r;m++){
 const M=BigInt(m), u=BigInt(r-m), goal=16n*S**M;
 let lo=S,hi=16n*S+1n;
 while(hi-lo>1n){ const mid=(lo+hi)>>1n; if(mid**M<=goal) lo=mid; else hi=mid; }
 if(!(lo**M<=goal && goal<(lo+1n)**M))throw new Error('root bracket: '+m);
 const num=BigInt(r-2)*S-M*lo,den=u*S;
 if(num<=0n){impossible++;continue;}
 if(!(4096n*num**u<25n*den**u))throw new Error('Gram upper: '+m);
 checked++;
}
if(checked!==44||impossible!==4)throw Error('count mismatch');
console.log(JSON.stringify({rankUpper:r,checked,impossible,pass:true}));
