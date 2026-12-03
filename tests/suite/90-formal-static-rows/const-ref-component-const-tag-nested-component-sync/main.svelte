<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const x = 1}
	{x}
	{#snippet prop()}<Child>{#snippet t()}{x}{/snippet}</Child>{/snippet}
</Child>
