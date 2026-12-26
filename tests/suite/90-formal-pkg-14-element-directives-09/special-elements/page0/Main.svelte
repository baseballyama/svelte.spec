<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import Child from './Child.svelte';
	let c = $state.raw(build(0));
	let f = $state.raw(build({fn: 'f1'}));
	const fns = build({a1: {fn: 'a1'}, window1: {fn: 'window1'}, window1x: {fn: 'window1x'}, document1: {fn: 'document1'}, document1x: {fn: 'document1x'}, body1: {fn: 'body1'}, body1x: {fn: 'body1x'}, window2: {fn: 'window2'}, window2x: {fn: 'window2x'}, document2: {fn: 'document2'}, document2x: {fn: 'document2x'}, body2: {fn: 'body2'}, body2x: {fn: 'body2x'}, b2: {fn: 'b2'}});
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { c = build(1); },
		() => { f = build({fn: 'f2'}); },
		() => { c = build(0); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div use:fns.a1></div><svelte:window use:fns.window1 {@attach f} {@attach fns.window1x} /><svelte:document use:fns.document1 {@attach f} {@attach fns.document1x} /><svelte:body use:fns.body1 {@attach f} {@attach fns.body1x} />{#if c}<Child {fns} {f} />{/if}
