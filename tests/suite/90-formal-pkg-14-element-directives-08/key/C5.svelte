<svelte:options runes={true} />
<script>
	import C5_0 from './C5_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	let o = $state.raw(build({'@att1': {fn: 'a', ret: {fn: 'undo a'}}, '@att0': 1}, read));
	let shown = $state.raw(true);
	const ops = [
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
{#if shown}
	<C5_0 o={o} />
{/if}
{#snippet failed()}failed{/snippet}
</svelte:boundary>
