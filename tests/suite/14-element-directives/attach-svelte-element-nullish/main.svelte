<script>
	let tag = $state('div');
	function att(node) {
		console.log('attach', node.nodeName);
		return () => console.log('cleanup', node.nodeName);
	}
</script>

<button onclick={() => (tag = tag ? null : 'p')}>toggle</button>
<svelte:element this={tag} {@attach att} />
