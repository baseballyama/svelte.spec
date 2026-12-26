<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { f: () => f, n: () => n, o: () => o };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	let n = $state.raw(build(1, read));
	let o = $state.raw(build({'data-o': 1}, read));
	let shown = $state.raw(true);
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
	<C0_0 {@attach a} {@attach f} data-n={n} o={o} />
	<C0_1 {@attach f} />
{/if}
