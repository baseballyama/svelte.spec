<script>
	let items = $state([1]);
</script>

{#each items as x}
	{@const x = 2}
	<p>{x}</p>
{/each}
