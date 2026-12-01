<script>
	let items = $state([{ a: 1 }]);
</script>

{#each items as { a }}
	<button onclick={() => (a = 2)}>x</button>
{/each}
