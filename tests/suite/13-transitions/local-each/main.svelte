<script>
	let show = $state(false);
	let items = $state(['a', 'b']);

	function t(node, params, { direction }) {
		console.log(`${node.textContent} ${direction}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => items.push('c')}>push</button>
<button onclick={() => items.shift()}>shift</button>
<button onclick={() => (items = [])}>clear</button>

{#if show}
	{#each items as item (item)}
		<p transition:t>{item}</p>
	{:else}
		<p transition:t>empty</p>
	{/each}
{/if}
