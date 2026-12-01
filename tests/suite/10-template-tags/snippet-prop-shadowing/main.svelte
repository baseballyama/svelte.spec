<script>
	import Child from './Child.svelte';
</script>

<Child row={1}>
	{#snippet row()}x{/snippet}
</Child>
