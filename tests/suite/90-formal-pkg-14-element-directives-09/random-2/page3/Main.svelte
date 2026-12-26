<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state.raw(build(1));
	let c = $state.raw(build(0));
	let t = $state.raw(build('h2'));
	let u = $state.raw(build('s'));
	let f = $state.raw(build(null));
	let xs = $state.raw(build([6, 3, 4, 1]));
	const fns = build({d1: {fn: 'd1'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d12: {fn: 'd12'}, d21: {fn: 'd21'}, d22: {fn: 'd22'}, d25: {fn: 'd25'}, d26: {fn: 'd26'}, d29: {fn: 'd29'}, d30: {fn: 'd30'}, d31: {fn: 'd31'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d36: {fn: 'd36'}, d37: {fn: 'd37'}, d38: {fn: 'd38'}, d39: {fn: 'd39'}, d40: {fn: 'd40'}, d41: {fn: 'd41'}, d42: {fn: 'd42'}, d43: {fn: 'd43'}, d44: {fn: 'd44'}, d51: {fn: 'd51'}, d52: {fn: 'd52'}, d54: {fn: 'd54'}, d55: {fn: 'd55'}, d56: {fn: 'd56'}, d61: {fn: 'd61'}, d62: {fn: 'd62'}, d63: {fn: 'd63'}, d64: {fn: 'd64'}, d65: {fn: 'd65'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { t = build(null); xs = build([4, 3, 6, 1]); },
		() => { c = build(1); f = build(null); },
		() => { n = build(0); xs = build([1, 6, 5, 3, 2]); },
		() => { u = build('u'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#key n}<svelte:element this={u} use:fns.d1 style:color={c ? "red" : null}><A {fns} {n} {c} {t} {u} {f} {xs}>{n}text</A></svelte:element>{#key n}<section {@attach c && fns.d5} {@attach n % 2 ? fns.d6 : f} data-n={n}>texttext</section><div use:fns.d9 use:fns.d10><b {@attach fns.d11} {@attach fns.d12} class:on={c}></b>{n}{n}</div>{#if c}{n}texttext{/if}{/key}{/key}{#if c}<svelte:element this={t} {@attach n % 2 ? fns.d21 : f} {@attach fns.d22} data-n={n}>{#if n % 2}{n}<b style:color={c ? "red" : null}></b>{/if}{#if !c}text{:else}text<b {@attach fns.d25} {@attach fns.d26} style:color={c ? "red" : null}></b>text{/if}</svelte:element><svelte:element this={t} {@attach fns.d29} {@attach n % 2 ? fns.d30 : f} class:on={c}><A {fns} {n} {c} {t} {u} {f} {xs}><b {@attach n % 2 ? fns.d31 : f} {@attach fns.d32} class:on={c}></b></A><div {@attach fns.d33} {@attach c && fns.d34} data-n={n}>{n}</div></svelte:element>{/if}<section {@attach n % 2 ? fns.d36 : f} {@attach n % 2 ? fns.d37 : f} class:on={c}><svelte:element this={u} {@attach c && fns.d38} {@attach c && fns.d39}><div {@attach n % 2 ? fns.d40 : f} style:color={c ? "red" : null}><b {@attach fns.d41} use:fns.d42 style:color={c ? "red" : null}></b></div><section {@attach n % 2 ? fns.d43 : f} use:fns.d44 style:color={c ? "red" : null}>{n}</section><B {fns} {n} {c} {t} {u} {f} {xs}>text</B></svelte:element></section>
