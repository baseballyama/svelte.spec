<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, f: () => f, o: () => o };
	let n = $state.raw(build(1, read));
	let f = $state.raw(build({fn: 'f', ret: {fn: 'undo f'}}, read));
	let o = $state.raw(build({'data-n': 5}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { n = build(2, read); },
		() => { o = build({'data-k': 6, 'data-n': 7}, read); },
		() => { f = build(null, read); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C0_0 data-n={n} {@attach f} data-m={1} {@attach f} />
	<C0_1 {@attach f} {...o} {@attach (node) => inline('i', node)} label={n} />
{/if}
