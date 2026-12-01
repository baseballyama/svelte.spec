<script>
	let { children } = $props();
</script>

<ul>
	{#each ['a', 'b'] as item, i}<li>{@render children(item, i)}</li>{/each}
</ul>
