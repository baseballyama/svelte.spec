<svelte:options runes={true} />
<script>
	import C10_0 from './C10_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { f: () => f };
	let f = $state.raw(build({fn: 'b', ret: {fn: 'undo b'}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
{#if shown}
	<C10_0 {@attach build({fn: 'a', ret: {fn: 'undo a', throws: 'boom a'}})} {@attach f} />
{/if}
{#snippet failed()}failed{/snippet}
</svelte:boundary>
