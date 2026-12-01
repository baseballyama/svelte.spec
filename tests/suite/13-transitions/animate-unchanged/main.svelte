<script>
	let items = $state([1, 2, 3]);

	function move(node, { from, to }) {
		console.log(`${node.id}`);
		return { duration: 100 };
	}

	function out(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => items.push(items.length + 1)}>push</button>
<button onclick={() => items.shift()}>shift</button>
<button onclick={() => items.unshift(0)}>unshift</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move out:out>{item}</li>
	{/each}
</ul>
