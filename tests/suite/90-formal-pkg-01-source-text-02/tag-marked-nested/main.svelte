<script>
	export let x = 0;
</script>

{#each [1] as i}
	{const a = i}
	<p>{a}{x}</p>
{/each}
