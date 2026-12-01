<script>
	let items = $state([1, 2]);

	function move(node, { from, to }) {
		return {
			duration: 100,
			css: (t, u) => `margin-top: ${u * (from.top - to.top)}px`,
			tick: (t) => console.log(`${node.id} ${from.top}->${to.top} ${t}`)
		};
	}
</script>

<button onclick={() => items.reverse()}>reverse</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move>{item}</li>
	{/each}
</ul>
