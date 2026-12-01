<script>
	let tag = $state('em');
	function attachment(node) {
		console.log('attach', node.nodeName);
		return () => console.log('cleanup', node.nodeName);
	}
</script>

<button onclick={() => (tag = 'strong')}>change</button>
<svelte:element this={tag} {@attach attachment}>x</svelte:element>
