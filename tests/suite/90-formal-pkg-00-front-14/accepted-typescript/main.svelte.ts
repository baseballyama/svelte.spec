import type { Internal } from 'svelte/internal/client';
import { type Hook } from './types.js';
interface $a { n: number }
type box<T> = { v: T };
declare const declared: $a;
export const box = $state<box<number>>({ v: 1 } as box<number>);
let raw: number[] | undefined = $state.raw([1]) satisfies number[];
const total = $derived<number>(box!.v + (raw as number[]).length);
export class A<T> implements box<T> {
	declare readonly d: Internal;
	private value: T | null = $state(null);
	readonly double?: number = $derived(total * 2);
	get v(): T { return this.value!; }
}
export function f(a: string): string;
export function f(a: any, b?: Hook): any { return typeof declared === a ? b : a; }
export type { box as Box };
export default (<T,>(x: T): T => x) as unknown;
