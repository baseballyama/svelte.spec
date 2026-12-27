import { log } from './log.js';
import type { Shape } from './never.svelte.js';
import { shape, type Point, grow } from './shape.svelte.js';
interface Local { n: number }
type Sum = Local['n'] | string;
let n: number | undefined = $state<number>(1);
const sum: Sum = $derived((n as number) + (shape satisfies Point).x!);
declare const nothing: Shape;
log(sum as unknown);
$effect.root((): void => { $effect((): void => { log(sum!); }); });
export function add(by: number): void;
export function add(by: number, more?: Shape): Sum { n! += by; (shape as any).x = by; log(sum); return sum; }
export { grow };
export type { Local };
