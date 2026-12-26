<svelte:options runes={true} />
<script>
	import C7_0 from './C7_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let n = $state.raw(build(1, read));
	let shown = $state.raw(true);
	const ops = [
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
{#if shown}
	<C7_0 {@attach a} {@attach n} />
{/if}
{#snippet failed()}failed{/snippet}
</svelte:boundary>
