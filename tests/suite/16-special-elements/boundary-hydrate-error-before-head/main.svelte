<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
