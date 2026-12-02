<script>
	let things = $state([1, 2, 3, 4, 5]);

	function flip(node, { from, to }, params) {
		const dy = from.top - to.top;
		return {
			delay: params.delay,
			duration: 100,
			tick: (t, u) => (node.dataset.dy = String(u * dy))
		};
	}
</script>

<button onclick={() => (things = [5, 2, 3, 4, 1])}>swap</button>

<div>
	{#each things as thing, i (thing)}
		<p id="i{thing}" animate:flip={{ delay: i * 10 }}>{thing}</p>
	{/each}
</div>
