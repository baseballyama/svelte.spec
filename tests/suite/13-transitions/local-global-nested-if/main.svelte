<script>
	let outer = $state(false);
	let inner = $state(true);

	function t(node, params, { direction }) {
		console.log(`${node.className} ${direction}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>

{#if outer}
	{#if inner}
		<p class="local" transition:t></p>
		<p class="global" transition:t|global></p>
		<p class="explicit-local" transition:t|local></p>
	{/if}
{/if}
