<script>
	let show = $state(true);
	function att(node) {
		return () => console.log('cleanup', node.isConnected);
	}
	function fade(node) {
		return { duration: 100, tick: () => {} };
	}
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {@attach att} out:fade></div>
{/if}
