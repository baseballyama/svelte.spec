<script>
	let which = $state('a');
	function make(label) {
		return (node) => {
			console.log('attach ' + label);
			return () => console.log('cleanup ' + label);
		};
	}
	const fns = { a: make('a'), b: make('b') };
</script>

<button onclick={() => (which = which === 'a' ? 'b' : 'a')}>switch</button>
<div {@attach fns[which]}></div>
