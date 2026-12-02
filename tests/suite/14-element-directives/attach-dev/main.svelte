<script>
	let show = $state(true);
	let n = $state(0);
	function att(node) {
		console.log('attach', node.nodeName, n);
		return () => console.log('cleanup', node.isConnected);
	}
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {@attach att}></div>
{/if}
