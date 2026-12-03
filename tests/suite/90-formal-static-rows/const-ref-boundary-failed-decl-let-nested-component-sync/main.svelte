<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	{let x = 1}
	{x}
	{#snippet failed()}<Child>{#snippet t()}{x}{/snippet}</Child>{/snippet}
</svelte:boundary>
