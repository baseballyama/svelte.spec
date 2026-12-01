<script>
	let color = $state('red');
	let size = $state(1);
	function colorize(node) {
		node.setAttribute('data-color', color);
		console.log('colorize', color);
		return () => console.log('uncolorize', color);
	}
	function resize(node) {
		console.log('resize', size);
	}
</script>

<button onclick={() => (color = 'blue')}>color</button>
<div {@attach colorize} {@attach resize}></div>
