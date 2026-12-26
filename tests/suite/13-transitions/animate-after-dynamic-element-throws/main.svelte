<script>
	let broken = $state(false);
	let items = $state([]);
	let o = null;

	function move(node, { from, to }) {
		console.log(`${node.id} ${from.top}->${to.top}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (broken = true)}>break</button>
<button onclick={() => (items = [1, 2])}>show</button>
<button onclick={() => (items = [2, 1])}>reverse</button>

<svelte:boundary>
	{#if broken}<svelte:element this={'p'}>{o.x}</svelte:element>{/if}
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>

{#each items as item (item)}
	<i id="i{item}" animate:move>{item}</i>
{/each}
