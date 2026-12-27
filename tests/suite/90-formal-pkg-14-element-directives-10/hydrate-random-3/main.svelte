<svelte:options runes />
<script>
	import { build, canon, capture, captured, take } from './lib.js';
	import A from './A.svelte';
	import B from './B.svelte';
	capture();
	let n = $state.raw(build(2));
	let c = $state.raw(build(1));
	let t = $state.raw(build('nav'));
	const u = build('s');
	let f = $state.raw(build(null));
	let xs = $state.raw(build([2, 1]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d3: {fn: 'd3'}, d7: {fn: 'd7'}, d12: {fn: 'd12'}, d13: {fn: 'd13'}, d14: {fn: 'd14'}, d17: {fn: 'd17'}, d18: {fn: 'd18'}, d20: {fn: 'd20'}, d21: {fn: 'd21'}, d22: {fn: 'd22'}, d23: {fn: 'd23'}, d25: {fn: 'd25'}, d26: {fn: 'd26'}, d28: {fn: 'd28'}, d29: {fn: 'd29'}});
	const ops = [
		() => {  },
		() => { c = build(1); t = build(null); xs = build([2, 3, 1, 6, 5]); },
		() => { f = build({fn: 'f1'}); },
		() => { n = build(2); t = build('code'); xs = build([1, 6, 3, 5]); },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:element this={u} {@attach n % 2 ? fns.d1 : f} use:fns.d2 style:color={c ? "red" : null}><A {fns} {n} {c} {t} {u} {f} {xs}><svelte:element this={u} {@attach c && fns.d3} data-n={n}>{n}{n}</svelte:element>{#if n % 2}text{/if}</A></svelte:element><svelte:element this={u} {@attach n % 2 ? fns.d7 : f} style:color={c ? "red" : null}>{#each xs as x (x)}<i class:on={c}>{x}</i>{/each}<B {fns} {n} {c} {t} {u} {f} {xs}>{#key n}{n}{n}{/key}</B></svelte:element>
