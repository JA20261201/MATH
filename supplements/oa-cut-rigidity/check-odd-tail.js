function binaryCommutator(p,m,polynomial){
 const size=2**m,order=size-1;
 const times=(a,b)=>{let s=0;while(b){if(b&1)s^=a;b>>=1;a<<=1;if(a&size)a^=polynomial}return s};
 const pow=(x,n)=>{let y=1;while(n){if(n&1)y=times(y,x);x=times(x,x);n>>=1}return y};
 let dt=0;for(let a=2;a<size;a++){let y=1,t=0;do{y=times(y,a);t++}while(y!==1&&t<=order);if(t===order){dt=a;break}}if(!dt||order%p)throw Error("bad field");
 const F=(i,j)=>((i+p)%p)*p+(j+p)%p,h=p*p,zeta=pow(dt,order/p),tau=pow(dt,p);
 const zeros=()=>Array.from({length:h},()=>Array(h).fill(0));
 function assemble(fn){let a=zeros();for(let i=0;i<p;i++)for(let j=0;j<p;j++){let v=fn(i,j);a[F(i,j)][F(i,j)]=v;a[F(i+1,j)][F(i+1,j+1)]=v}return a}
 function gauss(A,w){let a=A.map(x=>x.slice()),r=0;for(let c=0;c<w;c++){let k=r;while(k<a.length&&a[k][c]===0)k++;if(k===a.length)continue;[a[k],a[r]]=[a[r],a[k]];let v=pow(a[r][c],order-1);a[r]=a[r].map(x=>times(v,x));for(let k=0;k<a.length;k++)if(k!==r&&a[k][c]){let v=a[k][c];a[k]=a[k].map((x,t)=>x^times(v,a[r][t]))}r++}return [r,a]}
 function mm(a,b){return a.map(v=>b[0].map((_,j)=>v.reduce((t,x,k)=>t^times(x,b[k][j]),0)))}
 let I=zeros().map((x,i)=>x.map((_,j)=>+(i===j))),g=i=>pow(tau,i);
 for(let i=0;i<p;i++){let rho=times(g((i+p-1)%p),pow(g(i),order-1));if(pow(rho,p)===1)throw Error("bad denominator")}
 let [rank,H]=gauss(assemble((i,j)=>g(i)).map((x,i)=>x.concat(I[i])),h);
 if(rank!==h)throw Error("singular H");let J=H.map(x=>x.slice(h)),B=mm(assemble((i,j)=>times(g(i),pow(zeta,i))),J),C=mm(assemble((i,j)=>times(g(i),pow(zeta,j))),J),BC=mm(B,C),CB=mm(C,B),comm=gauss(BC.map((x,i)=>x.map((v,j)=>v^CB[i][j])),h)[0];
 if(comm!==h)throw Error("commutator not full");return {p,field:size,primitive:dt,zeta,tau,h,firstSliceRank:rank,commRank:comm}
}
for(const z of [[3,4,0x13],[5,8,0x11d],[7,6,0x43]]) console.log(JSON.stringify(binaryCommutator(...z)));
