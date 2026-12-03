<script>
	import Child from './Child.svelte';
</script>

<Child>
	{let x = 1}
	{x}
	{#snippet prop()}{@const x = 2}{x}{/snippet}
</Child>
