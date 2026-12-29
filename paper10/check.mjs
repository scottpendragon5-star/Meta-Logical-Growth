import assert from 'node:assert/strict'
import { maximize, translate } from './levels.mjs'

assert.equal(maximize(2),null)
assert.equal(maximize(6),'[9][9]')
assert.equal(maximize(20,0),'(0,0,0)(1,1,1)[9999]')
assert.equal(maximize(20,2),'(0,0)(1,1)[99][9][9]')
assert.equal(maximize(20),'[999][9][9][9][9][9]')
assert.equal(translate(20,2,1).target,'4 * value((0,0)(1,1)[99]) + 8')
assert.equal(translate(14,1,0).target,'4000000001')
assert.equal(translate(14,1,1).target,'14')
for (let n=3;n<=128;n++) for(const d of [0,1,2,3,Infinity]) {
  assert.equal(maximize(n,d).length,n)
  assert.equal(maximize(n,d),maximize(n,Math.min(d,Math.floor((n-3)/3))))
}

// Independent finite example. Literal words have length k>=1 and value
// k or 2k. A suffix of cost 2+t maps a positive h to 2*(2*h+2+t).
// Enumerate all source values and compute exact target costs backwards.
const sets=new Map(), costs=new Map()
function values(d,n) {
  const key=d+':'+n
  if (sets.has(key)) return sets.get(key)
  const s=new Set()
  for (let i=1;i<=n;i++) {
    s.add(i); s.add(2*i)
    if (d) for (let t=0;i+2+t<=n;t++)
      for (const h of values(d-1,i)) s.add(2*(2*h+2+t))
  }
  sets.set(key,s)
  return s
}
function shortest(d,v) {
  const key=d+':'+v
  if (costs.has(key)) return costs.get(key)
  let b=v%2?v:v/2
  if (d && v%2===0)
    for(let h=1;2*h+2<=v/2;h++)
      b=Math.min(b,shortest(d-1,h)+v/2-2*h)
  costs.set(key,b)
  return b
}
let checks=0
for(let n=1;n<=9;n++) for(let d=1;d<=4;d++) {
  const s=values(d,n)
  const top=Math.max(...s)
  if (n>=3) assert.equal(top,4*Math.max(...values(d-1,n-2))+4)
  for(let j=0;j<d;j++){
    const t=n-2*(j+1)
    const expected=t<1?n:2*Math.max(...values(d-j-1,t))+2+2*j
    assert.equal(Math.max(...[...s].map(v=>shortest(j,v))),expected)
    assert.equal(shortest(j,top),expected)
    checks++
  }
}
console.log('BM4 winner checks through 128 symbols and '+checks+' exhaustive toy costs passed.')

// Branching model in Section 5 restricted to nonempty strings of ones.
// Store the exponent z of the value 2^z-1. Enumerate every tree shape and
// leaf length allocation. The inverse problem uses binary decomposition.
const shapes=new Map()
function exponents(d,n) {
  const key=d+':'+n
  if (shapes.has(key)) return shapes.get(key)
  const result=new Set(Array.from({length:n},(_,i)=>i+1))
  if (d>0) for (let i=1;i<=n-4;i++) {
    for (const a of exponents(d-1,i))
      for (const b of exponents(d-1,n-3-i)) {
        const z=2**a+2**b+1
        assert(Number.isSafeInteger(z))
        result.add(z)
      }
  }
  shapes.set(key,result)
  return result
}
function minTree(d,z) {
  if (d===0 || z<5) return z
  const positions=[...(z-1).toString(2)].reverse().flatMap((v,i)=>v==='1'?[i]:[])
  if(positions.length===1) positions.splice(0,1,positions[0]-1,positions[0]-1)
  if(positions.length!==2 || positions[0]<1) return z
  return Math.min(z,3+minTree(d-1,positions[0])+minTree(d-1,positions[1]))
}
let branches=0
for (let n=1;n<=13;n++) for(let d=1;d<=3;d++) {
  const s=exponents(d,n)
  const top=Math.max(...s)
  for(let j=0;j<d;j++){
    const t=n-4*(j+1)
    const bill=t<1?n:2**Math.max(...exponents(d-j-1,t))+3+4*j
    assert.equal(Math.max(...[...s].map(z=>minTree(j,z))),bill)
    assert.equal(minTree(j,top),bill)
    branches++
  }
}
console.log(branches+' branching translation costs verified by enumeration and inverse decoding.')
