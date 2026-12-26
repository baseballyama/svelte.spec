<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	let n = $state.raw(build(2));
	const c = build(0);
	let t = $state.raw(build('p'));
	let u = $state.raw(build('s'));
	let f = $state.raw(build({fn: 'f2'}));
	let xs = $state.raw(build([5, 6]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d26: {fn: 'd26'}, d31: {fn: 'd31'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d38: {fn: 'd38'}, d39: {fn: 'd39'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => { n = build(0); t = build('p'); f = build(null); },
		() => { n = build(1); xs = build([6, 1, 3, 5, 4]); },
		() => { t = build('h2'); f = build(null); },
		() => { n = build(0); u = build('s'); f = build({fn: 'f1'}); xs = build([1, 6]); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<i {@attach fns.d1} use:fns.d2 style:color={c ? "red" : null}>{x}</i><section style:color={c ? "red" : null}>{#if !c}{n}{n}{n}{:else}text{/if}</section><svelte:element this={u} data-n={n}><A {fns} {n} {c} {t} {u} {f} {xs}><b {@attach n % 2 ? fns.d10 : f} class:on={c}></b>text</A>{#if !c}<b use:fns.d11></b>{n}{n}{/if}</svelte:element><B {fns} {n} {c} {t} {u} {f} {xs}>{#if !c}text{:else}{n}text{/if}{#if !c}texttext<b style:color={c ? "red" : null}></b>{:else}text{n}{/if}</B>{/each}
