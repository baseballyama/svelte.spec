<script>
	let items = $state([1, 2, 3]);

	function move() {
		return { duration: 100 };
	}

	function out() {
		return { duration: 100 };
	}
</script>

<button onclick={() => (items = [1])}>remove</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move out:out>{item}</li>
	{/each}
</ul>
