<script>
	import Child from './Child.svelte';
</script>

<Child let:item={x}>
	{#snippet children()}{x}{/snippet}
</Child>
