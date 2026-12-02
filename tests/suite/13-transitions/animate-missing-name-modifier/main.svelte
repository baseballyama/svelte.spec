<script>
	let items = $state([1, 2]);
</script>

{#each items as item (item)}
	<li animate:|x>{item}</li>
{/each}
