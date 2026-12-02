<script>
	function foo(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}

	let list = $state([]);
	let id = 0;
</script>

<button onclick={() => list.push({ id: id++ })}>push</button>
<button onclick={() => list.splice(0, 1)}>shift</button>
<button onclick={() => (list = [])}>clear</button>

<ul>
	{#each list as item (item.id)}
		<li out:foo>{item.id}</li>
	{/each}
</ul>
