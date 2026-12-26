<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	let tag = $state.raw(build('p'));
	const fns = build({a1: {fn: 'a1'}, b2: {fn: 'b2'}, a3: {fn: 'a3'}, b4: {fn: 'b4'}, b5: {fn: 'b5'}, a6: {fn: 'a6'}, b6: {fn: 'b6'}, a7: {fn: 'a7'}});
	$effect.pre(callback('pre p1'));
	$effect.pre(callback('pre p2'));
	$effect(callback('e1()', '~e1'));
	$effect(callback('e2()', '~e2'));
	const ops = [
		() => { tag = build('b'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div use:fns.a1><div {@attach fns.b2}></div><Child {fns} {tag}><div use:fns.a3></div><Leaf {fns} /></Child></div><Leaf {fns} /><div {@attach fns.b4}></div>
