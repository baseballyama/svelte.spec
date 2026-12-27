<svelte:options runes />
<script>
	import { build, canon, capture, captured, take } from './lib.js';
	import B from './B.svelte';
	capture();
	let n = $state.raw(build(2));
	const c = build(1);
	const t = build('nav');
	let u = $state.raw(build('u'));
	let f = $state.raw(build(null));
	let xs = $state.raw(build([6]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d13: {fn: 'd13'}, d14: {fn: 'd14'}, d15: {fn: 'd15'}, d22: {fn: 'd22'}, d23: {fn: 'd23'}, d24: {fn: 'd24'}, d27: {fn: 'd27'}, d28: {fn: 'd28'}, d31: {fn: 'd31'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d35: {fn: 'd35'}, d36: {fn: 'd36'}, d40: {fn: 'd40'}, d41: {fn: 'd41'}, d44: {fn: 'd44'}, d45: {fn: 'd45'}, d46: {fn: 'd46'}, d47: {fn: 'd47'}, d49: {fn: 'd49'}, d50: {fn: 'd50'}, d55: {fn: 'd55'}, d56: {fn: 'd56'}});
	const ops = [
		() => { n = build(2); f = build({fn: 'f2'}); xs = build([4, 1, 3, 2]); },
		() => { f = build({fn: 'f1'}); xs = build([4, 3, 6, 1]); },
		() => { u = build('u'); xs = build([1]); },
		() => {  },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<i>{x}</i>{/each}<section {@attach n % 2 ? fns.d1 : f} {@attach fns.d2} {@attach n % 2 ? fns.d3 : f} class:on={c}><B {fns} {n} {c} {t} {u} {f} {xs}><svelte:element this={t} {@attach fns.d4} {@attach n % 2 ? fns.d5 : f} {@attach n % 2 ? fns.d6 : f} data-n={n}>text{n}{n}</svelte:element></B><section use:fns.d9 {@attach c && fns.d10} {@attach c && fns.d11} data-n={n}><B {fns} {n} {c} {t} {u} {f} {xs}>text<b use:fns.d13 data-n={n}></b><b {@attach n % 2 ? fns.d14 : f}></b></B><section {@attach n % 2 ? fns.d15 : f} class:on={c}>{n}</section></section>{#if c}{#if c}{n}{:else}text{n}text{/if}<div {@attach fns.d22} {@attach n % 2 ? fns.d23 : f} {@attach c && fns.d24} style:color={c ? "red" : null}>text<b use:fns.d27 {@attach c && fns.d28} style:color={c ? "red" : null}></b></div>{#key n}{n}<b {@attach n % 2 ? fns.d31 : f} class:on={c}></b>{n}{/key}{/if}</section>
