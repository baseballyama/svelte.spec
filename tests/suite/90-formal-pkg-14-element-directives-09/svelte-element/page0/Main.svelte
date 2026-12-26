<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Leaf from './Leaf.svelte';
	let n = $state.raw(build(1));
	let tag = $state.raw(build('div'));
	const fns = build({a1: {fn: 'a1'}, a2: {fn: 'a2'}, b2: {fn: 'b2'}, b3: {fn: 'b3'}, a4: {fn: 'a4'}, b4: {fn: 'b4'}, a5: {fn: 'a5'}, b6: {fn: 'b6'}, a7: {fn: 'a7'}});
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { tag = build('p'); },
		() => { n = build(2); },
		() => { tag = build(null); },
		() => { tag = build(undefined); n = build(3); },
		() => { tag = build('h1'); },
		() => { tag = build('p'); n = build(4); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div use:fns.a1><svelte:element this={tag} use:fns.a2 {@attach fns.b2}>{n}<div {@attach fns.b3}></div><Leaf {fns} /><svelte:element this={tag} use:fns.a4 {@attach fns.b4}><div use:fns.a5></div></svelte:element></svelte:element></div><div {@attach fns.b6}></div>
