function primeTail(p,m,polynomial){
 const size=2**m,order=size-1;
 const times=(a,b)=>{let s=0;while(b){if(b&1)s^=a;b>>=1;a<<=1;if(a&size)a^=polynomial}return s};
 const pow=(x,n)=>{let y=1;while(n){if(n&1)y=times(y,x);x=times(x,x);n>>=1}return y};
 let dt=0;for(let a=2;a<size;a++){let y=1,t=0;do{y=times(y,a);t++}while(y!==1&&t<=order);if(t===order){dt=a;break}}if(!dt||order%p)throw Error('bad field');
 const zz=pow(dt,order/p), floorMod=i=>((i%p)+p)%p, ids=[0,1,-1], pairs=[[0,1],[0,2],[1,2]], d=3*p;
 function rank(a){let r=0;for(let c=0;c<d;c++){let k=r;while(k<d&&!a[k][c])k++;if(k===d)continue;[a[k],a[r]]=[a[r],a[k]];let v=pow(a[r][c],order-1);a[r]=a[r].map(x=>times(x,v));for(let b=r+1;b<d;b++)if(a[b][c]){let v=a[b][c];a[b]=a[b].map((x,j)=>x^times(v,a[r][j]))}r++}return r}
 const results=[];
 for(let delta=1;delta<=p-2;delta++){let K=Array.from({length:d},()=>Array(d).fill(0));
  function insert(pair,input,other,z){let val=pow(zz,floorMod(z*ids[other]));K[p*pair+z][p*input+z]^=val;K[p*pair+floorMod(z+1)][p*input+floorMod(z+1+delta)]^=val}
  pairs.forEach(([i,j],k)=>{for(let z=0;z<p;z++){insert(k,i,j,z);insert(k,j,i,z)}});
  let r=rank(K);if(r!==3*p-1)throw Error('wrong rank');results.push(r)
 }return {p,field:size,deltas:results.length,koszulRanks:results}
}
for(const f of [[3,4,0x13],[5,8,0x11d],[7,6,0x43],[11,10,0x409]])console.log(JSON.stringify(primeTail(...f)));
