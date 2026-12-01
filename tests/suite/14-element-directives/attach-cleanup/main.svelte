<script>
	let show = $state(true);
	function attachment(node) {
		console.log('attach');
		return function () {
			console.log('cleanup', arguments.length, node.isConnected);
		};
	}
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {@attach attachment}></div>
{/if}
