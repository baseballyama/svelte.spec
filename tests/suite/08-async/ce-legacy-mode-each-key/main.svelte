<script>
	let p = 1;
</script>

{#each [1] as x (await p)}
	<p>{x}</p>
{/each}
