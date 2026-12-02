<script>
	let show = $state(true);
	let n = 0;
	function act(node) {
		const id = ++n;
		console.log('called', id, node.isConnected);
		return { destroy: () => console.log('destroy', id) };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<div use:act></div>
{/if}
