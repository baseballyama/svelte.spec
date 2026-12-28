import { log } from './log.js';
import { type Point, move } from './point.svelte.js';
import type { Never } from './never.js';
interface Local<T> { v: T }
type Either = Local<number> | null;
let n = $state<number>(1), either: Either = $state.raw({ v: 1 } as Local<number>);
const twice: number = $derived((n as number) * 2)!;
let { v, ...rest } = $derived(either as Local<number>);
abstract class Base<T> { protected abstract k: T; declare readonly d: Never; private readonly x: number = $state(5); get y(): number { return this.x; } }
class Impl extends Base<string> implements Local<string> { k = 'k'; v!: string; w?: number = $derived(this.y + 1); constructor(public$?: number) { super(); } }
$effect.root((): void => { $effect((): (() => void) => { log('effect', twice satisfies number, v); return () => {}; }); });
export function over(a: string): string;
export function over(this: unknown, a: any, b?: Point): any { (n as any) += 1; either!.v++; either = { v: n }; log(a, b, twice, v, rest); return a; }
export const cls = <T,>(x: T): void => { const i = new Impl(); log(i.k, i.v, i.w, move({ x: 1, y: 2 }), x as unknown as Never); };
