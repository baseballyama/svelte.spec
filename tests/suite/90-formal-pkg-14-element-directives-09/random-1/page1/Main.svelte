<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	const n = build(2);
	const c = build(1);
	let t = $state.raw(build('h1'));
	let u = $state.raw(build('u'));
	let f = $state.raw(build(null));
	let xs = $state.raw(build([2, 1]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d5: {fn: 'd5'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d9: {fn: 'd9'}, d11: {fn: 'd11'}, d12: {fn: 'd12'}, d14: {fn: 'd14'}, d15: {fn: 'd15'}, d16: {fn: 'd16'}, d17: {fn: 'd17'}, d18: {fn: 'd18'}, d19: {fn: 'd19'}, d20: {fn: 'd20'}, d25: {fn: 'd25'}, d29: {fn: 'd29'}, d30: {fn: 'd30'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d39: {fn: 'd39'}, d40: {fn: 'd40'}, d44: {fn: 'd44'}, d47: {fn: 'd47'}, d48: {fn: 'd48'}, d49: {fn: 'd49'}, d50: {fn: 'd50'}, d51: {fn: 'd51'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { t = build('p'); },
		() => { u = build('s'); f = build({fn: 'f2'}); xs = build([1]); },
		() => { xs = build([6, 3, 1]); },
		() => { u = build('s'); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if !c}<div {@attach n % 2 ? fns.d1 : f} {@attach c && fns.d2} {@attach fns.d3}>{#if n % 2}{n}<b {@attach c && fns.d5} {@attach fns.d6} use:fns.d7></b>{:else}{n}{/if}</div><svelte:element this={u} data-n={n}>{#each xs as x (x)}<i>{x}</i>{/each}</svelte:element>{:else}{#if c}<svelte:element this={u} {@attach fns.d9}>{n}<b {@attach c && fns.d11} {@attach fns.d12} data-n={n}></b>{n}</svelte:element><A {fns} {n} {c} {t} {u} {f} {xs}><b {@attach c && fns.d14} {@attach fns.d15} class:on={c}></b></A>{:else}{#each xs as x (x)}<i use:fns.d16 {@attach n % 2 ? fns.d17 : f} {@attach c && fns.d18} class:on={c}>{x}</i>{/each}{#each xs as x (x)}<i use:fns.d19 {@attach n % 2 ? fns.d20 : f} data-n={n}>{x}</i>{n}<b class:on={c}></b>text{/each}{/if}{/if}
