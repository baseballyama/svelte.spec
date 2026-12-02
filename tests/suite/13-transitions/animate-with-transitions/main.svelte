<script>
	let things = $state([1, 2, 3]);

	function move(node, { from, to }) {
		console.log(`animate ${node.id}`);
		return { duration: 100 };
	}

	function fade(node, params, { direction }) {
		console.log(`${direction} ${node.id}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (things = [4, 3, 2])}>update</button>

<ul>
	{#each things as thing (thing)}
		<li id="i{thing}" animate:move in:fade out:fade>{thing}</li>
	{/each}
</ul>
