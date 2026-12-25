<script>
	let p = $state(1);
</script>

{#each [1] as x (await p)}
	<p>{x}</p>
{/each}
