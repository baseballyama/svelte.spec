<script>
	let tag = $state('p');
	let el = $state();
	function action(node) {
		console.log('action ' + node.localName);
		return { destroy: () => console.log('destroy ' + node.localName) };
	}
</script>

<svelte:element this={tag} bind:this={el} use:action><input /></svelte:element>
<button onclick={() => (tag = 'h1')}>change</button>
<output>{el?.localName}</output>
