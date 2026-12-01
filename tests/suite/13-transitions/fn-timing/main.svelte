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
	<!-- created and removed with the enclosing branch, without any of its (local) transitions playing -->
	{#if true}
		<span in:t out:t></span>
	{/if}
{/if}
