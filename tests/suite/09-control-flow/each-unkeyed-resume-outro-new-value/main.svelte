<script>
	function slow(node) {
		return { duration: 1000, tick: (t) => (node.dataset.t = String(t)) };
	}
	let items = $state(['a', 'b']);
</script>

<button onclick={() => (items = [])}>clear</button>
<button onclick={() => (items = ['z'])}>z</button>
<div>{#each items as item, i}<span out:slow>{item}{i}</span>{/each}</div>
