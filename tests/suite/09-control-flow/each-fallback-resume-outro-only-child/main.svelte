<script>
	function slow(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
	let items = $state([]);
</script>

<button onclick={() => (items = ['a'])}>add</button>
<button onclick={() => (items = [])}>clear</button>
<output>{#each items as item}<p>{item}</p>{:else}<i out:slow>empty</i>{/each}</output>
<span>{items.length}</span>
