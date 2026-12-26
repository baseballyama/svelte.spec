<svelte:options runes={false} />
<script>
	import C3_0 from './C3_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let n = build(0, read);
	let shown = true;
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C3_0 label={'l'} {@attach a} {@attach (node) => inline('i', node)} data-x={1} {@attach n && a} {@attach null} />
{/if}
