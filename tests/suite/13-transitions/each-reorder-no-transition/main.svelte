<script>
	let numbers = $state([1, 2, 3, 4, 5]);

	function foo(node) {
		console.log(`called ${node.textContent}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (numbers = [1, 2, 5, 4, 3])}>reorder</button>

<section>
	{#each numbers as num (num)}
		<div transition:foo>{num}</div>
	{/each}
</section>
<section>
	{#each numbers as num}
		<div transition:foo>{num}</div>
	{/each}
</section>
