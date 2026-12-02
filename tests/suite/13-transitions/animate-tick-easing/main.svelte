<script>
	let things = $state([1, 2, 3, 4, 5]);

	function flip(node, { from, to }) {
		const dy = from.top - to.top;
		return {
			duration: 100,
			easing: node.id === 'i3' ? (p) => p * p : (p) => p,
			tick: (t, u) => (node.dataset.dy = String(u * dy))
		};
	}
</script>

<button onclick={() => (things = [5, 2, 3, 4, 1])}>swap</button>
<button onclick={() => (things = [1, 2, 4, 3, 5])}>restore</button>

<div>
	{#each things as thing (thing)}
		<p id="i{thing}" animate:flip>{thing}</p>
	{/each}
</div>
