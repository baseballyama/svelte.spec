<script>
	let visible = $state(false);

	function t(node, params, { direction }) {
		console.log(`${direction} ${node.isConnected}`);
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:t out:t></p>
{/if}
<!-- created and removed without transitions -->
{#if false}
	<p in:t out:t></p>
{/if}
