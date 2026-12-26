<svelte:options runes={false} />
<script>
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { f: () => f, n: () => n, o: () => o };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	let n = build(1, read);
	let o = build({'data-o': 1}, read);
	let shown = true;
	const ops = [
		() => { n = build(2, read); },
		() => { f = build({fn: 'g', ret: {fn: 'undo g'}}, read); o = build({'data-o': 2}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C1_0 {@attach a} {@attach f} data-n={n} o={o} />
	<C1_1 {@attach f} />
{/if}
