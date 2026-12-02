<script>
	let threshold = $state(5);

	function foo(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => threshold--}>dec</button>
<button onclick={() => threshold++}>inc</button>

{#each [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] as number}
	{#if threshold >= number}
		<div transition:foo|global>{number}</div>
	{/if}
{/each}
