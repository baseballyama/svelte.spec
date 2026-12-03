<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet pending()}<Child>{#snippet t()}{x}{/snippet}</Child>{/snippet}
</svelte:boundary>
