<script>
	let items = $state(['a', 'b']);
	function maybe(node, slow) {
		if (slow) return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (items = ['b'])}>remove a</button>
<button onclick={() => (items = [])}>clear</button>
<ul>{#each items as item (item)}<li out:maybe={item === 'a'}>{item}</li>{/each}</ul>
