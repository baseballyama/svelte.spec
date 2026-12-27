<svelte:options runes />
<script>
	import { build, canon, capture, captured, take } from './lib.js';
	capture();
	let n = $state.raw(build(1));
	let c = $state.raw(build(1));
	let f = $state.raw(build({fn: 'f1'}));
	const fns = build({a: {fn: 'a'}, b: {fn: 'b'}, c1: {fn: 'c1'}, c2: {fn: 'c2'}, d: {fn: 'd'}, e: {fn: 'e'}, g: {fn: 'g'}});
	const ops = [
		() => { n = build(2); },
		() => { c = build(0); },
		() => { f = build(null); c = build(1); },
		() => { f = build({fn: 'f2'}); },
	];
	export { canon, captured, take };
	export function op(k) {
		ops[k]();
	}
</script>

text {n}<div use:fns.a data-n={n} {@attach fns.b} class:on={c}><span {@attach c ? fns.c1 : fns.c2} style:color={c ? 'red' : null}>{n}<b use:fns.d></b></span><i></i><u {@attach f} {@attach f}></u></div><span></span><section use:fns.e>{#if c}<em use:fns.g>{n}</em>{/if}</section>
