<script>
	import Child from './Child.svelte';
	const ns = { C: Child };
</script>

<ns.C row={1}>
	{#snippet row()}x{/snippet}
</ns.C>
