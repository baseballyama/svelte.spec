<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import B from './B.svelte';
	let n = $state.raw(build(2));
	let c = $state.raw(build(0));
	let t = $state.raw(build('p'));
	let u = $state.raw(build('u'));
	let f = $state.raw(build(null));
	let xs = $state.raw(build([]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d8: {fn: 'd8'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d15: {fn: 'd15'}, d18: {fn: 'd18'}, d19: {fn: 'd19'}, d20: {fn: 'd20'}, d21: {fn: 'd21'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { c = build(0); t = build(null); f = build(null); xs = build([2]); },
		() => { c = build(0); u = build('u'); f = build({fn: 'f2'}); },
		() => { c = build(0); t = build('h2'); f = build(null); xs = build([6, 2, 4]); },
		() => { n = build(0); c = build(0); t = build('p'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<B {fns} {n} {c} {t} {u} {f} {xs}>{#each xs as x (x)}<i {@attach n % 2 ? fns.d1 : f} {@attach n % 2 ? fns.d2 : f} style:color={c ? "red" : null}>{x}</i>{/each}</B>
