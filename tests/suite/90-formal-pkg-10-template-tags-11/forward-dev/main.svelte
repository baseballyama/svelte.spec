<script>
	import Inner from './Inner.svelte';
</script>

<svelte:boundary>
	<Inner />
	{#snippet failed(e)}<p>{e.name}</p>{/snippet}
</svelte:boundary>
