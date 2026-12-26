<svelte:options runes={true} />
<script>
	import C1_0 from './C1_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let n = $state.raw(build(0, read));
	let shown = $state.raw(true);
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C1_0 label={'l'} {@attach a} {@attach (node) => inline('i', node)} data-x={1} {@attach n && a} {@attach null} />
{/if}
