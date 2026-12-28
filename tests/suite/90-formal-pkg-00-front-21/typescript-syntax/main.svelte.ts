import { log } from './log.js';
import { type Shape, area as size, type Shape as Other } from './shape.svelte.js';
export type { Shape } from './shape.svelte.js';
type Row = [string, number?];
let n: number = $state(3), list = $state<Array<number | null>>([1, , 2] as any), last!: string;
const tag = <T,>(parts: TemplateStringsArray, ...xs: T[]): string => parts.raw.join('|') + xs.join('&');
function* pairs(this: void, to: number = 2): Generator<Row> { outer: for (let i = 0 as number; ; i++) { for (const k of ['a', 'b'] as const) { if (i > to) break outer; if (i % 2) continue outer; yield [k, i]; } } }
abstract class Shape2<T extends object = {}> { [key: string]: any; static #made: number = 0; abstract side(): number; protected abstract readonly unit: string; #w = $state<number>(2); get w(): number { return this.#w!; } set w(v: number) { this.#w = v; } static make<U>(this: new () => U): U { Shape2.#made++; return new this(); } static get made(): number { return Shape2.#made; } }
class Square extends Shape2<{ x: 1 }> { declare foo: string; override side(): number { return this.w ** 2; } get unit() { return 'cm'; } }
export function operators(): void { n -= 1; (n as number) *= 4; n! --; ++(n as any); log(n, (n as number) - 2, -n!, n > 7 && !(n < 8), (n % 3) as unknown, typeof (n as any), n ?? 0, (n as any) | 1); [n, list[1]!] = [1 as number, 5]; log(n, list, 1 in list); last = 'l'; log(last!, last?.length!); }
export function heads(): void { let x: number; for (x of [7, 8] as number[]) n += x; for (const { a, b = 2 } of [{ a: 1 }] as { a: number; b?: number }[]) log(a, b); for (const [k, v] of pairs(2)) log(k, v); try { throw new Error('e'); } catch ({ message }: any) { log(message); } finally { log(n); } if (n) { interface Local {} } else log('no'); switch (n as number) { case 16 as number: log('case'); break; default: log('default'); } }
export function classes(): void { const s = Square.make(); s.w += 1; log(s.side(), s.unit, 'foo' in s, Square.made, size(s as Other), tag<number>`a${n as number}\n${2!}b`); }
export const later = async <T,>(x?: T, ...rest: T[]): Promise<number> => { const y = await (x as any); log(y, rest, later.length); return rest.length satisfies number; };
