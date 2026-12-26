<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state.raw(build(2));
	let c = $state.raw(build(1));
	const t = build(null);
	let u = $state.raw(build('s'));
	const f = build({fn: 'f1'});
	let xs = $state.raw(build([]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d8: {fn: 'd8'}, d9: {fn: 'd9'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d16: {fn: 'd16'}, d17: {fn: 'd17'}, d18: {fn: 'd18'}, d19: {fn: 'd19'}, d20: {fn: 'd20'}, d21: {fn: 'd21'}, d22: {fn: 'd22'}, d24: {fn: 'd24'}, d25: {fn: 'd25'}, d30: {fn: 'd30'}, d31: {fn: 'd31'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d35: {fn: 'd35'}, d36: {fn: 'd36'}, d37: {fn: 'd37'}, d38: {fn: 'd38'}, d39: {fn: 'd39'}, d49: {fn: 'd49'}, d50: {fn: 'd50'}, d58: {fn: 'd58'}, d59: {fn: 'd59'}, d63: {fn: 'd63'}, d64: {fn: 'd64'}, d65: {fn: 'd65'}, d66: {fn: 'd66'}, d67: {fn: 'd67'}, d68: {fn: 'd68'}, d69: {fn: 'd69'}, d70: {fn: 'd70'}, d71: {fn: 'd71'}, d72: {fn: 'd72'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => {  },
		() => {  },
		() => { c = build(1); u = build('s'); xs = build([1, 4, 6]); },
		() => { n = build(0); c = build(0); xs = build([1, 4, 3]); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:element this={u} {@attach n % 2 ? fns.d1 : f} {@attach c && fns.d2} {@attach fns.d3}>{#each xs as x (x)}<i data-n={n}>{x}</i><B {fns} {n} {c} {t} {u} {f} {xs}><b {@attach c && fns.d4} {@attach c && fns.d5} data-n={n}></b>text<b use:fns.d8 {@attach n % 2 ? fns.d9 : f}></b></B><section {@attach n % 2 ? fns.d10 : f} {@attach c && fns.d11}>texttext<b {@attach fns.d16} {@attach fns.d17} style:color={c ? "red" : null}></b></section>{/each}{#each xs as x (x)}<i style:color={c ? "red" : null}>{x}</i>{#each xs as x (x)}<i use:fns.d18 {@attach fns.d19} class:on={c}>{x}</i>{/each}<A {fns} {n} {c} {t} {u} {f} {xs}>{n}<b {@attach c && fns.d20} {@attach c && fns.d21} data-n={n}></b></A>{#if !c}<b {@attach c && fns.d22} style:color={c ? "red" : null}></b>text{/if}{/each}</svelte:element>{#each xs as x (x)}<i {@attach c && fns.d24}>{x}</i><A {fns} {n} {c} {t} {u} {f} {xs}><div {@attach c && fns.d25} data-n={n}>texttext<b {@attach fns.d30} class:on={c}></b></div></A>{#each xs as x (x)}<i {@attach c && fns.d31} use:fns.d32>{x}</i>{#each xs as x (x)}<i use:fns.d33 data-n={n}>{x}</i>{/each}<section use:fns.d34 class:on={c}><b use:fns.d35 class:on={c}></b><b {@attach n % 2 ? fns.d36 : f} use:fns.d37></b></section>{/each}<section data-n={n}>{#each xs as x (x)}<i {@attach n % 2 ? fns.d38 : f} data-n={n}>{x}</i>{n}{/each}</section>{/each}
