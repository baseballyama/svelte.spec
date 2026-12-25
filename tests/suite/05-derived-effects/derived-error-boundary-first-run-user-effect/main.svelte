<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(error)}<p>{error}</p>{/snippet}
</svelte:boundary>
