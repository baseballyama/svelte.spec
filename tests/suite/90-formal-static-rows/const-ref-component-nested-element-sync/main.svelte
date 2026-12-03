<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const x = 1}
	<div>
		{#snippet s()}{x}{/snippet}
		{@render s()}
	</div>
</Child>
