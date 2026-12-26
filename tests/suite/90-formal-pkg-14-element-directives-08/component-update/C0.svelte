<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { f: () => f, n: () => n, o: () => o };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	const b = build({fn: 'b'}, read);
	const c = build({fn: 'c', ret: {fn: 'undo c'}}, read);
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	let n = $state.raw(build(1, read));
	let o = $state.raw(build({m: {fn: 'm', ret: {fn: 'undo m'}}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { f = build({fn: 'g', ret: {fn: 'undo g'}}, read); },
		() => { f = build(null, read); },
		() => { f = build('', read); },
		() => { f = build({fn: 'h'}, read); },
		() => { n = build(2, read); },
		() => { n = build(3, read); f = build({fn: 'f', ret: {fn: 'undo f'}}, read); },
		() => { o = build({m: {fn: 'l', ret: {fn: 'undo l'}}}, read); },
		() => { o = build({m: 0}, read); n = build(0, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C0_0 {@attach f} {@attach n % 2 ? a : b} {@attach n % 2 ? (node) => inline('i', node) : (node) => inline('j', node)} {@attach o.m} {@attach n > 2 && c} />
{/if}
