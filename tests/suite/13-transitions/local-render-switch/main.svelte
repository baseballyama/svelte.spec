<script>
	let which = $state(true);

	function t(node, params, { direction }) {
		console.log(`${node.textContent} ${direction}`);
		return { duration: 100 };
	}
</script>

{#snippet a()}
	<p transition:t>a</p>
{/snippet}

{#snippet b()}
	<p transition:t>b</p>
{/snippet}

<button onclick={() => (which = !which)}>switch</button>

{@render (which ? a : b)()}
