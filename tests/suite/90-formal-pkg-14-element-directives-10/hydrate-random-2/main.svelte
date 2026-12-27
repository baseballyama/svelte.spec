<svelte:options runes />
<script>
	import { build, canon, capture, captured, take } from './lib.js';
	capture();
	let n = $state.raw(build(2));
	const c = build(0);
	let t = $state.raw(build('mark'));
	let u = $state.raw(build('u'));
	let f = $state.raw(build({fn: 'f1'}));
	let xs = $state.raw(build([3, 5, 2]));
	const fns = build({d1: {fn: 'd1'}, d2: {fn: 'd2'}, d6: {fn: 'd6'}, d7: {fn: 'd7'}, d10: {fn: 'd10'}, d11: {fn: 'd11'}, d12: {fn: 'd12'}, d13: {fn: 'd13'}, d14: {fn: 'd14'}, d15: {fn: 'd15'}, d16: {fn: 'd16'}, d18: {fn: 'd18'}, d19: {fn: 'd19'}, d21: {fn: 'd21'}, d22: {fn: 'd22'}, d23: {fn: 'd23'}, d24: {fn: 'd24'}, d25: {fn: 'd25'}});
	const ops = [
		() => { n = build(3); },
		() => { n = build(2); t = build('nav'); u = build('s'); f = build({fn: 'f1'}); xs = build([5, 3, 6, 2]); },
		() => { f = build({fn: 'f2'}); xs = build([5]); },
		() => { u = build('u'); },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

{#each xs as x (x)}<i style:color={c ? "red" : null}>{x}</i>{/each}<svelte:element this={t} use:fns.d1 {@attach n % 2 ? fns.d2 : f}>{#each xs as x (x)}<i class:on={c}>{x}</i>{/each}{#key n}<section style:color={c ? "red" : null}>{n}</section><div data-n={n}>{n}</div>{#each xs as x (x)}<i {@attach c && fns.d6}>{x}</i>{n}{/each}{/key}<div style:color={c ? "red" : null}><svelte:element this={t} {@attach fns.d7}>{n}<b use:fns.d10 data-n={n}></b><b use:fns.d11 {@attach c && fns.d12} data-n={n}></b></svelte:element></div></svelte:element>
