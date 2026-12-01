<script>
	let show = $state(false);
	let key = $state(0);

	function t(node, params, { direction }) {
		console.log(`${node.textContent} ${direction}`);
		return {};
	}
</script>

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => key++}>key</button>

{#if show}
	{#key key}
		<p in:t out:t>{key}</p>
	{/key}
{/if}
