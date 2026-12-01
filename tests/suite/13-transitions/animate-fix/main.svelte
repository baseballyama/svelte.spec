<script>
	let items = $state([1, 2]);

	function move(node, { from, to }) {
		return { duration: 100 };
	}

	function out(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (items = [2])}>remove</button>
<button onclick={() => (items = [1, 2])}>restore</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" style="transform: rotate(1deg)" animate:move out:out>{item}</li>
	{/each}
</ul>
