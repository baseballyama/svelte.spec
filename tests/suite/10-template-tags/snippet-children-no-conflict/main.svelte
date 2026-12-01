<script>
	import Child from './Child.svelte';
</script>

<Child>
	<!-- comment -->
	{#snippet children()}x{/snippet}
	{#snippet other()}y{/snippet}
</Child>
<div>
	text
	{#snippet children()}x{/snippet}
	{@render children()}
</div>
