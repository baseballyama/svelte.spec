<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<Child />
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
