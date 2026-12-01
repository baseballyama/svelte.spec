<script>
	let items = $state([1, 2]);
	let tag = $state('li');

	function move(node, { from, to }) {
		console.log(`${node.tagName} ${node.id} ${from.top}->${to.top}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => (tag = tag === 'li' ? 'div' : 'li')}>tag</button>

<ul>
	{#each items as item (item)}
		<svelte:element this={tag} id="i{item}" animate:move>{item}</svelte:element>
	{/each}
</ul>
