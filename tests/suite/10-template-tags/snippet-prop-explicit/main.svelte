<script>
	import Child from './Child.svelte';
</script>

{#snippet bold(v)}<b>{v}</b>{/snippet}

<Child item={bold} />
