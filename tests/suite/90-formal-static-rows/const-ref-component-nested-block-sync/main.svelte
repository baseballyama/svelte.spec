<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const x = 1}
	{#if true}
		{#snippet s()}{x}{/snippet}
		{@render s()}
	{/if}
</Child>
