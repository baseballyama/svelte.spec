<svelte:options runes />
<script>
	import { build, canon, capture, captured, take } from './lib.js';
	import B from './B.svelte';
	capture();
	let n = $state.raw(build(2));
	const c = build(1);
	let t = $state.raw(build('code'));
	let u = $state.raw(build('u'));
	const f = build(null);
	let xs = $state.raw(build([]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d11: {fn: 'd11'}, d14: {fn: 'd14'}, d15: {fn: 'd15'}, d16: {fn: 'd16'}, d17: {fn: 'd17'}, d18: {fn: 'd18'}, d21: {fn: 'd21'}, d22: {fn: 'd22'}, d23: {fn: 'd23'}, d24: {fn: 'd24'}, d27: {fn: 'd27'}, d28: {fn: 'd28'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d36: {fn: 'd36'}});
	const ops = [
		() => { n = build(2); t = build(null); xs = build([4, 1, 5, 2]); },
		() => { n = build(1); },
		() => { u = build('s'); xs = build([1]); },
		() => { n = build(3); u = build('s'); xs = build([]); },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

<B {fns} {n} {c} {t} {u} {f} {xs}><section {@attach c && fns.d1} data-n={n}><svelte:element this={u} {@attach c && fns.d2} style:color={c ? "red" : null}>{n}{n}text</svelte:element>{#each xs as x (x)}<i {@attach fns.d6} {@attach fns.d7} class:on={c}>{x}</i>{/each}</section>{#if !c}<div class:on={c}>{n}<b use:fns.d11 style:color={c ? "red" : null}></b>{n}</div>{#if c}<b class:on={c}></b>text<b use:fns.d14 {@attach n % 2 ? fns.d15 : f} data-n={n}></b>{/if}<div {@attach n % 2 ? fns.d16 : f} class:on={c}><b {@attach c && fns.d17} class:on={c}></b></div>{:else}{#key n}<b {@attach n % 2 ? fns.d18 : f} class:on={c}></b>{n}text{/key}{#each xs as x (x)}<i {@attach fns.d21} {@attach fns.d22}>{x}</i>{/each}{/if}</B>{#key n}<div {@attach n % 2 ? fns.d23 : f} {@attach fns.d24} data-n={n}><div style:color={c ? "red" : null}>text<b {@attach c && fns.d27} data-n={n}></b></div></div>{/key}
