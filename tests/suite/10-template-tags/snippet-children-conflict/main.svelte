<script>
	import Child from './Child.svelte';
</script>

<Child>
	text
	{#snippet children()}x{/snippet}
</Child>
