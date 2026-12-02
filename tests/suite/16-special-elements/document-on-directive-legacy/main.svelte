<script>
	let events = [];
	function tooltip(node, text) {
		const handler = () => (events = [...events, text + ':' + (node === document)]);
		node.addEventListener('visibilitychange', handler);
		return { destroy: () => node.removeEventListener('visibilitychange', handler) };
	}
</script>

<svelte:document on:click={() => (events = [...events, 'click'])} use:tooltip={'action'} />
<output>{events.join(',')}</output>
