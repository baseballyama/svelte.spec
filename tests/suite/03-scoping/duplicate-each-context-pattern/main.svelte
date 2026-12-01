<script>
	let items = $state([[1, 2]]);
</script>

{#each items as [x, x]}
	<p>{x}</p>
{/each}
