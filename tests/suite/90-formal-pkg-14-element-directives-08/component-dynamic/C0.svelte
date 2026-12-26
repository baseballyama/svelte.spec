<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';
	import C0_2 from './C0_2.svelte';
	import C0_3 from './C0_3.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, f: () => f };
	let n = $state.raw(build(1, read));
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	const components = [C0_0, C0_1, C0_2, C0_3];
	let Current = $state.raw(C0_0);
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
	<Current data-n={n} {@attach f} {@attach (node) => inline('i', node)} />
{/if}
