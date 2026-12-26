<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	const n = build(1);
	let c = $state.raw(build(1));
	let tag = $state.raw(build('p'));
	let xs = $state.raw(build([{id: 1, tag: 'b', a: {fn: 'x1'}, b: {fn: 'y1'}}, {id: 2, tag: 'b', a: {fn: 'x2'}, b: {fn: 'y2'}}]));
	const fns = build({a1: {fn: 'a1'}, b1: {fn: 'b1'}});
	const ops = [
		() => { tag = build('b'); xs = build([{id: 2, tag: 'i', a: {fn: 'x2'}, b: {fn: 'y2'}}, {id: 1, tag: 'b', a: {fn: 'x1'}, b: {fn: 'y1'}}]); },
		() => { c = build(0); tag = build('p'); },
		() => { c = build(1); xs = build([{id: 1, tag: 'u', a: {fn: 'x1'}, b: {fn: 'z1'}}]); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if c}<svelte:element this={tag} use:fns.a1 {@attach fns.b1}>{n}</svelte:element>{/if}{#each xs as x (x.id)}<svelte:element this={x.tag} use:x.a {@attach x.b}>{x.id}</svelte:element>{/each}
