<script>
	import Child from './Child.svelte';
	let which = $state('a');
	function make(label) {
		return (node) => {
			console.log('attach ' + label, node.nodeName);
			return () => console.log('cleanup ' + label);
		};
	}
	const fns = { a: make('a'), b: make('b'), none: null };
</script>

<button onclick={() => (which = 'b')}>b</button>
<button onclick={() => (which = 'none')}>none</button>
<Child {@attach fns[which]} />
