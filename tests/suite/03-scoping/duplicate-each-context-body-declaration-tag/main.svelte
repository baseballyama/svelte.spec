<script>
	let items = $state([1]);
</script>

{#each items as x, i}
	{const i = 2}
	<p>{x}{i}</p>
{/each}
