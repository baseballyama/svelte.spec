<script>
	import Child from './Child.svelte';
</script>

<svelte:component this={Child} foo={1}>
	{#snippet foo()}x{/snippet}
</svelte:component>
