<script>
	import Row from './Row.svelte';
	import { stats } from './stats.js';

	let { promise } = $props();
	let show = $state(false);

	export function runs() {
		return stats.runs;
	}
	export function mountRow() {
		stats.runs = 0;
		show = true;
	}
</script>

<svelte:boundary>
	<i>{await promise}</i>
	{#snippet pending()}<i>pending</i>{/snippet}
</svelte:boundary>

{#if show}
	<Row />
{/if}
