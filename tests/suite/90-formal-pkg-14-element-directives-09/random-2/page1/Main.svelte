<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state.raw(build(3));
	let c = $state.raw(build(1));
	let t = $state.raw(build('p'));
	let u = $state.raw(build('u'));
	let f = $state.raw(build({fn: 'f2'}));
	let xs = $state.raw(build([3, 4, 2, 6, 5]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d5: {fn: 'd5'}, d7: {fn: 'd7'}, d8: {fn: 'd8'}, d11: {fn: 'd11'}, d21: {fn: 'd21'}, d22: {fn: 'd22'}, d23: {fn: 'd23'}, d24: {fn: 'd24'}, d25: {fn: 'd25'}, d26: {fn: 'd26'}, d27: {fn: 'd27'}, d31: {fn: 'd31'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d35: {fn: 'd35'}, d36: {fn: 'd36'}, d41: {fn: 'd41'}, d42: {fn: 'd42'}, d43: {fn: 'd43'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { n = build(0); t = build('h1'); xs = build([]); },
		() => { n = build(3); t = build(null); u = build('s'); xs = build([1, 6, 4]); },
		() => { c = build(0); f = build(null); },
		() => { n = build(1); c = build(0); t = build(null); u = build('u'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<B {fns} {n} {c} {t} {u} {f} {xs}><svelte:element this={t} {@attach c && fns.d1} use:fns.d2><svelte:element this={t} class:on={c}>text<b {@attach n % 2 ? fns.d5 : f}></b></svelte:element><B {fns} {n} {c} {t} {u} {f} {xs}>{n}<b style:color={c ? "red" : null}></b><b {@attach n % 2 ? fns.d7 : f} {@attach fns.d8} data-n={n}></b></B>{#if n % 2}{n}<b {@attach fns.d11}></b>{/if}</svelte:element>{#if !c}<A {fns} {n} {c} {t} {u} {f} {xs}>text</A>{#if n % 2}{n}{n}{n}{/if}{:else}{#if n % 2}text{:else}{n}{n}<b use:fns.d21 style:color={c ? "red" : null}></b>{/if}<svelte:element this={u} class:on={c}>text{n}<b {@attach n % 2 ? fns.d22 : f}></b></svelte:element>{/if}</B>
