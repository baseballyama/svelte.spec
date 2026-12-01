<script>
	let show = $state(true);
	let count = $state(0);
	function a(node, value) {
		const payload = {
			update() {},
			destroy() {
				console.log('destroy', this === payload, arguments.length, node.isConnected);
			}
		};
		return payload;
	}
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:a={count}></div>
{/if}
