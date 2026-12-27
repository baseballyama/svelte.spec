import { onMount, tick } from 'svelte';
export const s = $state({ n: 1 });
export const set = () => { s.n = 2; };
let t = $state(1);
export const next = () => (t += 1);
const d = $derived(s.n + t);
export const read = () => d;
export function f(s) { s = arguments; return () => arguments; }
export function* g() { yield 1; }
export function h() {
	$inspect.trace('h');
	return $effect.tracking();
}
{ let d = 1; d = 2; }
export const C = class state {};
export class A {
	a = $state(1);
	b() {}
	#a = 2;
	constructor() {
		this.a = this.#a;
		this.c = $state(3);
		this.c = 4;
	}
}
export { onMount, tick };
