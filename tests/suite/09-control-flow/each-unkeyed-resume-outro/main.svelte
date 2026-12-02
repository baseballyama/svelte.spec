<script>
	function slow(node) {
		return { duration: 1000, tick: (t) => (node.style.opacity = String(t)) };
	}
	let items = $state([1, 2]);
</script>

<button onclick={() => (items = [])}>clear</button>
<button onclick={() => items.push(items.length + 1)}>push</button>
<div>{#each items as item}<span transition:slow>{item}</span>{/each}</div>
