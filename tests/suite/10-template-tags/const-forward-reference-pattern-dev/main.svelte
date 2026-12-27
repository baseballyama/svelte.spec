<script>
	import Inner from './Inner.svelte';
</script>

<svelte:boundary>
	<Inner b={2} />
	{#snippet failed(error)}<p>{error.name}</p>{/snippet}
</svelte:boundary>
