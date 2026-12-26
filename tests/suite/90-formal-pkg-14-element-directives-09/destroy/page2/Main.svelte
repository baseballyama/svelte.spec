<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Leaf from './Leaf.svelte';
	let n = $state.raw(build(0));
	const tag = build('p');
	const fns = build({a1: {fn: 'a1'}, b2: {fn: 'b2'}, a3: {fn: 'a3'}, b3: {fn: 'b3'}, b4: {fn: 'b4'}, b5: {fn: 'b5'}, a6: {fn: 'a6'}, b7: {fn: 'b7'}});
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { n = build(1); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div use:fns.a1>{#if n}<div {@attach fns.b2}></div>{/if}<svelte:element this={tag} use:fns.a3 {@attach fns.b3}><div {@attach fns.b4}></div><Leaf {fns} /></svelte:element></div><Leaf {fns} /><div {@attach fns.b5}></div>
