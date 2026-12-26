<svelte:options runes={true} />
<script>
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';
	import C2_2 from './C2_2.svelte';
	import C2_3 from './C2_3.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, f: () => f };
	let n = $state.raw(build(1, read));
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	const components = [C2_0, C2_1, C2_2, C2_3];
	let Current = $state.raw(C2_0);
	let shown = $state.raw(true);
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
