<svelte:options runes={false} />
<script>
	import C1_0 from './C1_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { f: () => f, n: () => n, o: () => o };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	const b = build({fn: 'b'}, read);
	const c = build({fn: 'c', ret: {fn: 'undo c'}}, read);
	let f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	let n = build(1, read);
	let o = build({m: {fn: 'm', ret: {fn: 'undo m'}}}, read);
	let shown = true;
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
	<C1_0 {@attach f} {@attach n % 2 ? a : b} {@attach n % 2 ? (node) => inline('i', node) : (node) => inline('j', node)} {@attach o.m} {@attach n > 2 && c} />
{/if}
