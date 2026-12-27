<svelte:options runes />
<script>
	import { build, canon, capture, captured, take } from './lib.js';
	import Child from './Child.svelte';
	capture();
	let n = $state.raw(build(1));
	let c = $state.raw(build(1));
	let t = $state.raw(build('div'));
	let xs = $state.raw(build([1, 2, 3]));
	const fns = build({a: {fn: 'a'}, b: {fn: 'b'}, c: {fn: 'c'}, d: {fn: 'd'}, e: {fn: 'e'}, g: {fn: 'g'}, h: {fn: 'h'}, i: {fn: 'i'}, j: {fn: 'j'}, k: {fn: 'k'}, l: {fn: 'l'}, m: {fn: 'm'}, o: {fn: 'o'}});
	const ops = [
		() => { xs = build([3, 4, 1]); },
		() => { c = build(0); },
		() => { t = build('section'); },
		() => { n = build(2); c = build(1); },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<div use:fns.a {@attach fns.b}>{x}<b {@attach fns.c}></b></div>{/each}{#if c}<span use:fns.d></span>{:else}<i use:fns.e></i>{/if}<svelte:element this={t} use:fns.g {@attach fns.h}><u use:fns.i></u></svelte:element>{#key n}<s {@attach fns.j}></s>{/key}<Child {fns} {n} {c}><em use:fns.k></em></Child>
