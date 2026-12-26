<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state.raw(build(2));
	let c = $state.raw(build(0));
	let t = $state.raw(build('h1'));
	let u = $state.raw(build('s'));
	const f = build({fn: 'f1'});
	let xs = $state.raw(build([2, 5, 6, 4, 3]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d4: {fn: 'd4'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d13: {fn: 'd13'}, d14: {fn: 'd14'}, d15: {fn: 'd15'}, d19: {fn: 'd19'}, d20: {fn: 'd20'}, d24: {fn: 'd24'}, d25: {fn: 'd25'}, d26: {fn: 'd26'}, d27: {fn: 'd27'}, d28: {fn: 'd28'}, d31: {fn: 'd31'}, d33: {fn: 'd33'}, d37: {fn: 'd37'}, d38: {fn: 'd38'}, d39: {fn: 'd39'}, d42: {fn: 'd42'}, d43: {fn: 'd43'}, d44: {fn: 'd44'}, d45: {fn: 'd45'}, d46: {fn: 'd46'}, d47: {fn: 'd47'}, d48: {fn: 'd48'}, d49: {fn: 'd49'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { c = build(0); t = build(null); u = build('u'); xs = build([4, 1, 5, 6]); },
		() => { n = build(2); u = build('s'); },
		() => { u = build('s'); },
		() => {  },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<div {@attach c && fns.d1} {@attach c && fns.d2} data-n={n}><section use:fns.d3 {@attach n % 2 ? fns.d4 : f} style:color={c ? "red" : null}>{#each xs as x (x)}<i style:color={c ? "red" : null}>{x}</i>{/each}<div {@attach fns.d5} {@attach fns.d6} class:on={c}><b {@attach n % 2 ? fns.d7 : f} data-n={n}></b>text</div>{#if !c}text{n}{n}{/if}</section></div>{#key n}<A {fns} {n} {c} {t} {u} {f} {xs}>{#each xs as x (x)}<i {@attach fns.d13} {@attach c && fns.d14} {@attach fns.d15} data-n={n}>{x}</i>texttexttext{/each}</A><B {fns} {n} {c} {t} {u} {f} {xs}><A {fns} {n} {c} {t} {u} {f} {xs}><b {@attach fns.d19} {@attach fns.d20} data-n={n}></b>{n}</A>{#each xs as x (x)}<i>{x}</i><b use:fns.d24 {@attach c && fns.d25} class:on={c}></b>{/each}</B><div {@attach n % 2 ? fns.d26 : f} {@attach n % 2 ? fns.d27 : f} {@attach c && fns.d28} class:on={c}><B {fns} {n} {c} {t} {u} {f} {xs}>text</B>{#key n}text<b {@attach n % 2 ? fns.d31 : f} class:on={c}></b>{/key}</div>{/key}
