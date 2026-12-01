<script>
	let show = $state(true);
	function a(node) {
		return { destroy: () => console.log('destroy', node.isConnected) };
	}
	function fade(node) {
		return { duration: 100, tick: () => {} };
	}
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:a out:fade></div>
{/if}
