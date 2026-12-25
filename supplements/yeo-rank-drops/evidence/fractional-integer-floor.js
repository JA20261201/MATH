const S=1n<<1100n;
function at(y){
  let z=y,k=1n,s=0n,c=0n;
  while(true){
    let q=(2n*S)/(k*z);
    if(!q)return [s,s+c+2n];
    s+=q;c++;k+=2n;z*=y*y;
  }
}
const [L,U]=at(3n);
const ceil=(x,y)=>(x+y-1n)/y;
for(let b=2;b<=500;b++){
  let n=BigInt(b),d=1n<<n,G=d*d-1n-n,[l,u]=at(2n*d+1n);
  let vals=[G-d,G-d-1n].map(k=>[ceil(k*l,U*n),ceil(k*u,L*n)]);
  if(vals.some(([x,y])=>x!==y)||vals[0][0]!==vals[1][0]) throw Error("unexpected b="+b);
}
console.log("integer +alpha floor comparison: b=2..500 no crossings, exact PASS (finite check)");
