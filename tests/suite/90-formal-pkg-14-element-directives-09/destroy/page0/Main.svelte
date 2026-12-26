<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Leaf from './Leaf.svelte';
	let c = $state.raw(build(1));
	let n = $state.raw(build(0));
	let tag = $state.raw(build('b'));
	let f = $state.raw(build({fn: 'f1'}));
	let xs = $state.raw(build([{id: 1, a: {fn: 'a1'}, b: {fn: 'b1'}, c: {fn: 'c1'}}, {id: 2, a: {fn: 'a2'}, b: {fn: 'b2'}, c: {fn: 'c2'}}]));
	const fns = build({a1: {fn: 'a1'}, b2: {fn: 'b2'}, a3: {fn: 'a3'}, b4: {fn: 'b4'}, a5: {fn: 'a5'}, b5: {fn: 'b5'}, a6: {fn: 'a6'}, a7: {fn: 'a7'}});
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { xs = build([{id: 3, a: {fn: 'a3'}, b: {fn: 'b3'}, c: {fn: 'c3'}}, {id: 2, a: {fn: 'a2'}, b: {fn: 'b2'}, c: {fn: 'c2'}}, {id: 1, a: {fn: 'a1'}, b: {fn: 'b1'}, c: {fn: 'c1'}}]); },
		() => { n = build(1); f = build({fn: 'f2'}); },
		() => { tag = build('i'); },
		() => { xs = build([{id: 2, a: {fn: 'a2'}, b: {fn: 'b2'}, c: {fn: 'c2'}}, {id: 4, a: {fn: 'a4'}, b: {fn: 'b4'}, c: {fn: 'c4'}}, {id: 3, a: {fn: 'a3'}, b: {fn: 'b3'}, c: {fn: 'c3'}}, {id: 5, a: {fn: 'a5'}, b: {fn: 'b5'}, c: {fn: 'c5'}}]); },
		() => { c = build(0); },
		() => { c = build(1); },
		() => { xs = build([{id: 5, a: {fn: 'a5'}, b: {fn: 'b5'}, c: {fn: 'c5'}}]); },
		() => { f = build(null); xs = build([]); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if c}<div use:fns.a1>{#if n}<div {@attach fns.b2}></div>{/if}<ul {@attach f} use:fns.a3>{#each xs as x (x.id)}<li use:x.a {@attach x.b}><svelte:element this={tag} {@attach x.c}><div {@attach fns.b4}></div></svelte:element></li>{/each}</ul><svelte:element this={tag} use:fns.a5 {@attach fns.b5}><div use:fns.a6></div><Leaf {fns} /></svelte:element></div>{/if}
