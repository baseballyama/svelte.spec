<script>
	let items = $state([1, 2]);
	let speed = $state(1);

	function move(node, { from, to }, params) {
		console.log(`${node.id} ${JSON.stringify(params)}`);
		return {};
	}
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => speed++}>speed</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move={{ speed }}>{item}</li>
	{/each}
</ul>
