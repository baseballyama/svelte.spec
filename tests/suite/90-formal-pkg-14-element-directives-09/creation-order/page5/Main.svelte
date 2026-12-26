<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	let n = $state.raw(build(2));
	let c = $state.raw(build(0));
	let t = $state.raw(build(null));
	const u = build('u');
	const f = build(null);
	let xs = $state.raw(build([4, 5, 2, 6]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d8: {fn: 'd8'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d12: {fn: 'd12'}, d13: {fn: 'd13'}, d17: {fn: 'd17'}, d19: {fn: 'd19'}, d20: {fn: 'd20'}, d22: {fn: 'd22'}, d23: {fn: 'd23'}, d24: {fn: 'd24'}, d25: {fn: 'd25'}, d26: {fn: 'd26'}, d27: {fn: 'd27'}, d31: {fn: 'd31'}, d34: {fn: 'd34'}, d35: {fn: 'd35'}, d36: {fn: 'd36'}, d37: {fn: 'd37'}, d41: {fn: 'd41'}, d47: {fn: 'd47'}, d51: {fn: 'd51'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { c = build(0); t = build(null); xs = build([6, 5, 4, 1, 2]); },
		() => { n = build(0); xs = build([2, 4, 1]); },
		() => { n = build(2); xs = build([2, 6]); },
		() => { n = build(3); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<A {fns} {n} {c} {t} {u} {f} {xs}><div {@attach fns.d1}><A {fns} {n} {c} {t} {u} {f} {xs}>{n}<b {@attach fns.d2}></b>text</A></div></A><section><svelte:element this={t} class:on={c}>{#each xs as x (x)}<i {@attach fns.d3} use:fns.d4 {@attach c && fns.d5} data-n={n}>{x}</i>{/each}<section {@attach fns.d6} {@attach fns.d7} class:on={c}><b {@attach c && fns.d8} style:color={c ? "red" : null}></b></section></svelte:element><svelte:element this={t} use:fns.d9 data-n={n}><div use:fns.d10 use:fns.d11 {@attach fns.d12} style:color={c ? "red" : null}><b use:fns.d13 data-n={n}></b>{n}</div><svelte:element this={t} data-n={n}>{n}<b {@attach n % 2 ? fns.d17 : f} style:color={c ? "red" : null}></b>{n}</svelte:element><svelte:element this={t} use:fns.d19 {@attach fns.d20} class:on={c}>texttext</svelte:element></svelte:element></section>{#key n}{#each xs as x (x)}<i {@attach n % 2 ? fns.d22 : f} data-n={n}>{x}</i>{#each xs as x (x)}<i use:fns.d23>{x}</i><b use:fns.d24 {@attach c && fns.d25} {@attach n % 2 ? fns.d26 : f} class:on={c}></b>{/each}{#if c}<b {@attach n % 2 ? fns.d27 : f} data-n={n}></b>{:else}text{n}{/if}<svelte:element this={t} use:fns.d31 data-n={n}>text</svelte:element>{/each}{/key}
