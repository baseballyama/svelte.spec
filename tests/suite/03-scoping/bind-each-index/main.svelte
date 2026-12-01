<script>
	let a = $state(['x']);
</script>

{#each a as x, i}
	<input bind:value={i} />
{/each}
