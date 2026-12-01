<script>
	let { items = ['a', 'b'] } = $props();
</script>

{#each items as item}
	<p>{item}</p>
{/each}
