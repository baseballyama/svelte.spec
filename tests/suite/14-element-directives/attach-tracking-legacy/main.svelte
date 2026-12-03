<svelte:options runes={false} />

<script>
	let color = 'red';
	let size = 1;
	function colorize(node) {
		node.setAttribute('data-color', color);
		console.log('colorize', color);
		return () => console.log('uncolorize', color);
	}
	function resize(node) {
		console.log('resize', size);
	}
</script>

<button on:click={() => (color = 'blue')}>color</button>
<div {@attach colorize} {@attach resize}></div>
