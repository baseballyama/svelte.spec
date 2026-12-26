<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	let n = $state.raw(build(0));
	let c = $state.raw(build(0));
	let t = $state.raw(build('h1'));
	let u = $state.raw(build('s'));
	const f = build(null);
	let xs = $state.raw(build([6]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d12: {fn: 'd12'}, d13: {fn: 'd13'}, d18: {fn: 'd18'}, d19: {fn: 'd19'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { c = build(0); t = build('h1'); xs = build([]); },
		() => { n = build(0); c = build(0); u = build('u'); },
		() => { t = build(null); },
		() => { n = build(2); u = build('u'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<i {@attach c && fns.d1} {@attach fns.d2} data-n={n}>{x}</i>{/each}
