<script>
	let tag = $state(null);
	function intro(node) {
		console.log('intro ' + node.localName);
		return { duration: 0 };
	}
</script>

<svelte:element this={tag} in:intro>x</svelte:element>
<button onclick={() => (tag = 'p')}>p</button>
<button onclick={() => (tag = 'h2')}>h2</button>
