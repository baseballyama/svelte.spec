<script>
	import Child from './Child.svelte';
</script>

<svelte:component this={Child}>
	<p>x</p>
	{#snippet children()}x{/snippet}
</svelte:component>
