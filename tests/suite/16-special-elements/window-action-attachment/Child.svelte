<script>
	function action(node) {
		console.log('action ' + (node === window));
		return { destroy: () => console.log('action destroy') };
	}
	function attachment(node) {
		console.log('attach ' + (node === window));
		return () => console.log('attach cleanup');
	}
	let w = $state();
</script>

<svelte:window use:action {@attach attachment} bind:this={w} />
<p>{w === window}</p>
