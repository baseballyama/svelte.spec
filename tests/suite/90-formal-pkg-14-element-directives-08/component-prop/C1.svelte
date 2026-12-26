<svelte:options runes={false} />
<script>
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, f: () => f, o: () => o };
	let n = build(1, read);
	let f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	let o = build({'data-n': 5}, read);
	let shown = true;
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
	<C1_0 data-n={n} {@attach f} data-m={1} {@attach f} />
	<C1_1 {@attach f} {...o} {@attach (node) => inline('i', node)} label={n} />
{/if}
