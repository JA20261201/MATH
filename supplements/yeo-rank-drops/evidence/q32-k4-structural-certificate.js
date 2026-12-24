{
function isqrt(n){if(n===0n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
let S=1000000n,N=0;
for(let [s,Es] of [[1,[60,61,62,63]],[2,[62,63]]])for(let E of Es){
 let R=E-16*s,H=4-s,rmax=E-13*(s+1)-1-s;
 for(let r=1;r<=rmax;r++){
  let br=BigInt(r),BR=BigInt(R),sq=isqrt((BR*S*S+br-1n)/br)+1n;
  // Verify sq/S is an upper sqrt(R/r); then top AᵀY volume².
  if(sq*sq*br<=BR*S*S)throw Error("sqrt bound");
  let p=(4n*S+sq)**(2n*br)*BR**br,den=(S*S*br)**br;
  if(r===1||R>=16*r){p*=BR**br;den*=br**br}
  else{p*=16n*BigInt(R-16)**BigInt(r-1);den*=BigInt(r-1)**BigInt(r-1)}
  if(p>=(1n<<BigInt(64*H))*den)throw Error("fail rank");
  N++;
 }
}
if(N!==175)throw Error("count");
console.log(JSON.stringify({part:1,pass:true}));
}
{
let r=47,S=1000000n,max=0n,arg=0;
for(let m=1;m<r;m++){
 let lo=S,hi=16n*S+1n,goal=16n*S**BigInt(m);
 while(hi-lo>1n){let x=(lo+hi)>>1n;if(x**BigInt(m)<=goal)lo=x;else hi=x}
 if(!(lo**BigInt(m)<=goal&&goal<(lo+1n)**BigInt(m)))throw Error("root bracket");
 let a=BigInt(r)*S-BigInt(m)*lo;if(a<=0n)continue;
 let den=(BigInt(r-m)*S)**BigInt(r-m),num=256n*a**BigInt(r-m);
 if(num>=16n*den)throw Error("fail high orbit");
 let cap=(1000n*num+den-1n)/den;if(cap>max){max=cap;arg=m}
}
if(max!==11039n||arg!==23)throw Error("unexpected max");
console.log(JSON.stringify({part:2,pass:true}));
}
