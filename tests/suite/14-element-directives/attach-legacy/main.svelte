<svelte:options runes={false} />

<script>
	let which = 'a';
	function make(label) {
		return (node) => {
			console.log('attach ' + label, node.nodeName);
			return () => console.log('cleanup ' + label);
		};
	}
	const fns = { a: make('a'), b: make('b') };
</script>

<button on:click={() => (which = 'b')}>switch</button>
<div {@attach fns[which]}></div>
