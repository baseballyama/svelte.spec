<script>
	import Child from './Child.svelte';
</script>

<svelte:component this={Child}>
	{@const x = 1}
	{x}
	{#snippet prop()}{x}{/snippet}
</svelte:component>
