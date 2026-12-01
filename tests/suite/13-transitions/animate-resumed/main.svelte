<script>
	let items = $state([1, 2, 3]);

	function move(node, { from, to }) {
		console.log(`animate ${node.id} ${from.top}->${to.top}`);
		return { duration: 100 };
	}

	function out(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (items = [2, 3])}>remove</button>
<button onclick={() => (items = [3, 2, 1])}>restore</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move out:out>{item}</li>
	{/each}
</ul>
