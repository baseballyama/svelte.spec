<svelte:options runes={false} />
<script>
	import C3_0 from './C3_0.svelte';
	import C3_1 from './C3_1.svelte';
	import C3_2 from './C3_2.svelte';
	import C3_3 from './C3_3.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, f: () => f };
	let n = build(1, read);
	let f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	const components = [C3_0, C3_1, C3_2, C3_3];
	let Current = C3_0;
	let shown = true;
	const ops = [
		() => { Current = components[1]; },
		() => { f = build({fn: 'g', ret: {fn: 'undo g'}}, read); n = build(2, read); },
		() => { Current = components[2]; },
		() => { f = build({fn: 'h', ret: {fn: 'undo h'}}, read); },
		() => { Current = components[3]; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<svelte:component this={Current} data-n={n} {@attach f} {@attach (node) => inline('i', node)} />
{/if}
