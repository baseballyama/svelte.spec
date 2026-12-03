<script>
	import Child from './Child.svelte';
</script>

<Child>
	{let x = 1}
	{x}
	{#snippet prop()}{#if true}{x}{/if}{/snippet}
</Child>
