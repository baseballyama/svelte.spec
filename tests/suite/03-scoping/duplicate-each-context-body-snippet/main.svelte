<script>
	let items = $state([1]);
</script>

{#each items as x}
	{#snippet x()}a{/snippet}
{/each}
