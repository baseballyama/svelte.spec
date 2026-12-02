<script>
	function slow(node) {
		return { duration: 1000, tick: (t) => (node.style.opacity = String(t)) };
	}
	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => (items = [])}>clear</button>
<button onclick={() => (items = ['c', 'b', 'a'])}>reverse</button>
<div>{#each items as item (item)}<span transition:slow>{item}</span>{/each}</div>
