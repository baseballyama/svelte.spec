<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Child from './Child.svelte';
	let n = $state.raw(build(1));
	let c = $state.raw(build(1));
	let xs = $state.raw(build([1, 2]));
	const fns = build({a1: {fn: 'a1'}, b2: {fn: 'b2'}, a3: {fn: 'a3'}, b4: {fn: 'b4'}, a5: {fn: 'a5'}, b6: {fn: 'b6'}, b7: {fn: 'b7'}, a8: {fn: 'a8'}, b9: {fn: 'b9'}, a10: {fn: 'a10'}, b11: {fn: 'b11'}, b12: {fn: 'b12'}, a13: {fn: 'a13'}, b14: {fn: 'b14'}, a15: {fn: 'a15'}});
	const ops = [
		() => { c = build(0); xs = build([3, 2, 4]); },
		() => { n = build(2); c = build(1); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div use:fns.a1><div {@attach fns.b2}></div><div use:fns.a3><div {@attach fns.b4}></div></div>{#if c}<div use:fns.a5><div {@attach fns.b6}></div></div>{:else}<div {@attach fns.b7}></div>{/if}{#each xs as x (x)}<div use:fns.a8>{x}<div {@attach fns.b9}>{x}</div></div>{/each}<Child {fns} {n}><div use:fns.a10><div {@attach fns.b11}></div></div></Child></div><div {@attach fns.b12}>{#key n}<div use:fns.a13></div>{/key}</div>
