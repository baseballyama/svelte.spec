<script>
	let things = [1, 2, 3];

	function move(node, { from, to }, params) {
		console.log(`${node.id} ${from.top}->${to.top} ${params}`);
		return { duration: 100, css: (t, u) => `margin-top: ${u * (from.top - to.top)}px` };
	}
</script>

<button on:click={() => (things = things.slice().reverse())}>reverse</button>

<ul>
	{#each things as thing (thing)}
		<li id="i{thing}" animate:move={thing}>{thing}</li>
	{/each}
</ul>
