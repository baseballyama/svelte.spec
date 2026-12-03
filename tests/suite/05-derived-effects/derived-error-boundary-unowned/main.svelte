<script>
	import Inner from './Inner.svelte';
</script>

<svelte:boundary>
	<Inner />
	{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
</svelte:boundary>
