<script>
	let tag = $state('em');
	function a(node) {
		console.log('apply', node.nodeName);
		return { destroy: () => console.log('destroy', node.nodeName) };
	}
</script>

<button onclick={() => (tag = 'strong')}>change</button>
<svelte:element this={tag} use:a>x</svelte:element>
