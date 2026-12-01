<script>
	let visible = $state(false);
	const params = { speed: 2 };

	function t(node, p, options) {
		console.log(`${node.id} ${p === params} ${options.direction}`);
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p id="both" transition:t={params}></p>
	<p id="in" in:t={params}></p>
	<p id="out" out:t={params}></p>
{/if}
