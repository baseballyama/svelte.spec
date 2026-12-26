<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state.raw(build(3));
	let c = $state.raw(build(0));
	let t = $state.raw(build('h1'));
	let u = $state.raw(build('u'));
	let f = $state.raw(build({fn: 'f1'}));
	let xs = $state.raw(build([3, 5]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d22: {fn: 'd22'}, d27: {fn: 'd27'}, d28: {fn: 'd28'}, d31: {fn: 'd31'}, d35: {fn: 'd35'}, d36: {fn: 'd36'}, d37: {fn: 'd37'}, d44: {fn: 'd44'}, d45: {fn: 'd45'}, d47: {fn: 'd47'}, d48: {fn: 'd48'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { n = build(0); t = build('p'); u = build('s'); xs = build([6]); },
		() => {  },
		() => { n = build(1); c = build(0); t = build('p'); f = build(null); xs = build([6, 3, 1, 4, 2]); },
		() => {  },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<section data-n={n}><B {fns} {n} {c} {t} {u} {f} {xs}>{#each xs as x (x)}<i {@attach fns.d1} {@attach fns.d2} class:on={c}>{x}</i>{/each}</B></section>{#key n}<A {fns} {n} {c} {t} {u} {f} {xs}><svelte:element this={u} {@attach c && fns.d3} {@attach fns.d4} style:color={c ? "red" : null}>text{n}</svelte:element><B {fns} {n} {c} {t} {u} {f} {xs}>text</B></A>{#if !c}{#key n}<b use:fns.d9 {@attach n % 2 ? fns.d10 : f} {@attach fns.d11} data-n={n}></b>{n}<b></b>{/key}{#if c}texttexttext{:else}{n}{n}{n}{/if}{:else}{#each xs as x (x)}<i {@attach n % 2 ? fns.d22 : f} class:on={c}>{x}</i>text{n}text{/each}{#each xs as x (x)}<i style:color={c ? "red" : null}>{x}</i>{/each}{#if n % 2}text{n}{:else}<b use:fns.d27 {@attach fns.d28} class:on={c}></b>{n}{/if}{/if}{/key}
