<script>
	let items = $state([1, 2]);

	function move(node) {
		return { duration: 100 };
	}

	function out(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (items = [0, 2])}>replace</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move out:out>{item}</li>
	{/each}
</ul>
