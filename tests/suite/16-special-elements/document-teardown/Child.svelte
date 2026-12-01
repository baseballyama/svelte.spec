<script>
	let { state = $bindable() } = $props();
	function action(node) {
		console.log('action ' + (node === document));
		return { destroy: () => console.log('destroy') };
	}
</script>

<svelte:document onvisibilitychange={() => console.log('event')} bind:visibilityState={state} use:action />
