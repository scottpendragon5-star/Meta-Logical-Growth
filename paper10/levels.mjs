// Symbolic BM4 descriptions only. No evaluation of a large output.
import { winner } from '../paper9/winner.mjs'
import { pathToFileURL } from 'node:url'
function valid(n) {
  if (!Number.isSafeInteger(n) || n<0) throw RangeError('Expected a nonnegative safe integer.')
}
export function maximize(n,d=Infinity) {
  valid(n)
  if (d!==Infinity) valid(d)
  if (n<3) return null
  const layers=Math.min(d,Math.floor((n-3)/3))
  return winner(n-3*layers).word+'[9]'.repeat(layers)
}

// The minimum cost at the target for this extremal value equals tau.
export function translate(n,d,j) {
  const word=maximize(n,d)
  valid(j)
  if (!word) return null
  if (d<=j || j>=Math.floor((n-3)/3))
    return {word,target:String(n)}
  const t=n-3*(j+1)
  const inner=maximize(t,d-j-1)
  // Blank matrices have an explicit output. Keep other outputs symbolic.
  const offset=5+3*j
  const direct=/^\[([0-9]+)\]$/.exec(inner)
  const target=direct ? String(4n*BigInt(direct[1])+BigInt(offset)) :
    '4 * value('+inner+') + '+offset
  return {word,target}
}
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [n,d='all',j='0']=process.argv.slice(2)
  const result=translate(Number(n),d==='all'?Infinity:Number(d),Number(j))
  if (!result) console.log('No description fits.')
  else {
    console.log('Maximizer = '+result.word)
    console.log('Exact worst-case target length = '+result.target)
  }
}
