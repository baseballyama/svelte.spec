<script>
	let items = null;
	const list = $state([{ n: 1 }]);
</script>

{#each $items ?? list as item}
	<button onclick={() => (item.n = 2)}>{item.n}</button>
{/each}
