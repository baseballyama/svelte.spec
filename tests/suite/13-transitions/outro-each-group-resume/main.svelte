<script>
	let items = $state([1, 2, 3]);

	function t(node, duration) {
		return { duration };
	}
</script>

<button onclick={() => (items = [1])}>remove</button>
<button onclick={() => (items = [1, 3])}>restore 3</button>

{#each items as item (item)}
	<p out:t={item === 2 ? 0 : 100}>{item}</p>
{/each}
