<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	let n = $state.raw(build(0));
	let c = $state.raw(build(0));
	let t = $state.raw(build('h2'));
	let u = $state.raw(build('u'));
	const f = build({fn: 'f2'});
	const xs = build([]);
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d8: {fn: 'd8'}, d9: {fn: 'd9'}, d14: {fn: 'd14'}, d15: {fn: 'd15'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { t = build(null); },
		() => { t = build('h2'); u = build('s'); },
		() => { c = build(1); t = build(null); },
		() => { n = build(3); c = build(0); u = build('u'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<i use:fns.d1 {@attach c && fns.d2} use:fns.d3 style:color={c ? "red" : null}>{x}</i>{/each}
