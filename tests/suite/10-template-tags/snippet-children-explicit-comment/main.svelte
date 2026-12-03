<script>
	import Child from './Child.svelte';
</script>

<Child>
	<!-- a comment -->
	{#snippet children()}
		The content
	{/snippet}
</Child>
