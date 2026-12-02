<script>
	let show = $state(true);
	let n = 0;
	function att(node) {
		const id = ++n;
		console.log('attach', id, node.isConnected);
		return () => console.log('cleanup', id);
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<div {@attach att}></div>
{/if}
