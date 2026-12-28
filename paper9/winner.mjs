// Print a maximizing description, without attempting to compute its value.
// node winner.mjs 20 [10|2] [literal|macro]
import { pathToFileURL } from 'node:url'

export function winner(n,base=10,macro=false) {
  if (!Number.isSafeInteger(n) || n<0 || ![2,10].includes(base))
    throw RangeError('Use a nonnegative integer character budget and base 10 or 2.')
  const decimal=base===10
  const tail=decimal?2:1
  const arg=s=>decimal?'['+s+']':'@'+s
  const digits=k=>(decimal?'9':'1').repeat(k)
  const literal=word=>({word,literalLength:BigInt(word.length)})
  if (n<=tail) return null
  if (macro && !decimal && n===3) return {word:'1@1',literalLength:4n}
  if (macro && n>=4) {
    const i=n-tail-1
    const h=BigInt(base)**BigInt(i)-1n
    return {word:digits(i)+arg(digits(1)),literalLength:(decimal?4n:2n)*h+BigInt(tail+3)}
  }
  if (decimal && n===12) return literal('(0)(1)(2)[9]')
  if (n < (decimal?13:8)) return literal(arg(digits(n-tail)))
  const cost=decimal?4:2
  const h=Math.floor((n-tail-3)/cost)
  const col=s=>decimal?'('+s+(','+s).repeat(h-1)+')':'#'+s.repeat(h)
  return literal(col('0')+col('1')+arg(digits(n-tail-2-cost*h)))
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [length,base='10',mode='literal']=process.argv.slice(2)
  if (!['literal','macro'].includes(mode)) throw Error('Specify literal or macro.')
  const result=winner(Number(length),Number(base),mode==='macro')
  if (result) {
    console.log(result.word)
    console.log('Minimum literal length = '+result.literalLength)
  } else console.log('No description fits.')
}
