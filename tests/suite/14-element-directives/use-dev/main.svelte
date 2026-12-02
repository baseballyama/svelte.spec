<script>
	let show = $state(true);
	let count = $state(0);
	function a(node, value) {
		console.log('called', node.nodeName, value);
		return {
			update: (v) => console.log('update', v),
			destroy: () => console.log('destroy', node.isConnected)
		};
	}
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:a={count}></div>
{/if}
