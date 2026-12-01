<script>
	let visible = $state(false);

	function t(node, params, options) {
		console.log(`fn ${options.direction}`);
		return (opts) => {
			console.log(`deferred ${JSON.stringify(opts)} ${node.isConnected}`);
			return { duration: 100, css: (t) => `opacity: ${t}` };
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t></p>
{/if}
