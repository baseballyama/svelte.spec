<svelte:options runes />
<script>
	import { build, callback } from '../lib.js';
	const n = build(1);
	let c = $state.raw(build(1));
	const t = build('h2');
	let u = $state.raw(build('s'));
	let f = $state.raw(build({fn: 'f2'}));
	let xs = $state.raw(build([3, 1]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d11: {fn: 'd11'}, d12: {fn: 'd12'}, d25: {fn: 'd25'}, d26: {fn: 'd26'}, d28: {fn: 'd28'}, d29: {fn: 'd29'}, d30: {fn: 'd30'}, d31: {fn: 'd31'}, d32: {fn: 'd32'}, d33: {fn: 'd33'}, d34: {fn: 'd34'}, d39: {fn: 'd39'}, d40: {fn: 'd40'}, d41: {fn: 'd41'}});
	$effect.pre(callback('pre p1'));
	$effect(callback('e1()', '~e1'));
	const ops = [
		() => {  },
		() => { u = build('s'); xs = build([2, 1, 5, 6, 4]); },
		() => {  },
		() => { c = build(1); f = build({fn: 'f2'}); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#key n}<section style:color={c ? "red" : null}><svelte:element this={u} {@attach c && fns.d1} {@attach n % 2 ? fns.d2 : f}>text</svelte:element>{#if n % 2}<b {@attach c && fns.d6} use:fns.d7 style:color={c ? "red" : null}></b>text{:else}text{/if}</section>{/key}<section class:on={c}>{#if !c}<div {@attach fns.d11} data-n={n}>text</div>{/if}</section>
